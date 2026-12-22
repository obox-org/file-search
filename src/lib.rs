use obox_ext_sdk::{
    ExtensionContext, OboxApi, OboxHostVTable, SearchProviderRegistration, OBOX_EXT_ABI_VERSION,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
mod store;
use std::fs::{self, File};
use std::io::{BufReader, Read};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock, RwLock};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const MAX_INDEX_ENTRIES: usize = 10_000_000;
const MAX_SCAN_DEPTH: usize = 64;

const DAILY_INTERVAL_HOURS: u64 = 24;
const DAILY_INTERVAL_MS: u64 = DAILY_INTERVAL_HOURS * 60 * 60 * 1000;
const SCHEDULER_CHECK_SECS: u64 = 60;
const INDEX_CACHE_FILENAME: &str = "file-index-v1.bin";
const INDEX_MAGIC_V1: &[u8; 8] = b"OBOXIDX1";
const INDEX_MAGIC_V2: &[u8; 8] = b"OBOXIDX2";
const INDEX_FORMAT_VERSION_V1: u32 = 1;
const INDEX_FORMAT_VERSION_V2: u32 = 2;
const MAX_STRING_BYTES: usize = 64 * 1024;

const MODE_IDLE: u8 = 0;
const MODE_FULL: u8 = 1;
const MODE_INCREMENTAL: u8 = 2;

fn mode_to_str(mode: u8) -> &'static str {
    match mode {
        MODE_FULL => "full",
        MODE_INCREMENTAL => "incremental",
        _ => "idle",
    }
}

fn last_mode_to_str(mode: u8) -> &'static str {
    match mode {
        MODE_FULL => "full",
        MODE_INCREMENTAL => "incremental",
        _ => "none",
    }
}

fn now_epoch_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0)
}

fn dir_mtime_ms(path: &Path) -> u64 {
    fs::metadata(path)
        .ok()
        .and_then(|m| m.modified().ok())
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0)
}

fn user_home_dir() -> Option<PathBuf> {
    if let Some(home) = std::env::var_os("HOME").filter(|v| !v.is_empty()) {
        return Some(PathBuf::from(home));
    }
    if let Some(profile) = std::env::var_os("USERPROFILE").filter(|v| !v.is_empty()) {
        return Some(PathBuf::from(profile));
    }
    if let (Some(drive), Some(path)) = (std::env::var_os("HOMEDRIVE"), std::env::var_os("HOMEPATH"))
    {
        let mut p = PathBuf::from(drive);
        p.push(path);
        return Some(p);
    }
    None
}

fn resolve_storage_dir(raw: &str) -> PathBuf {
    let trimmed = raw.trim();
    if let Some(rest) = trimmed
        .strip_prefix("~/")
        .or_else(|| trimmed.strip_prefix("~\\"))
    {
        if let Some(home) = user_home_dir() {
            return home.join(rest);
        }
    } else if trimmed == "~" {
        if let Some(home) = user_home_dir() {
            return home
                .join("obox")
                .join("storage")
                .join("file-search.community");
        }
    } else if !trimmed.is_empty() {
        return PathBuf::from(trimmed);
    }

    if let Some(home) = user_home_dir() {
        return home
            .join("obox")
            .join("storage")
            .join("file-search.community");
    }
    std::env::temp_dir().join("obox-file-search")
}

/// Fast lowercase helper that avoids UTF-8 char decoding on pure-ASCII names/paths
/// (95%+ of filesystem entries).
fn to_lowercase_fast(s: &str) -> String {
    if s.is_ascii() {
        s.to_ascii_lowercase()
    } else {
        s.to_lowercase()
    }
}

/// Normalizes a path to lowercase with `/` separators and counts separator depth
/// in a single pass, eliminating all per-query path allocations during search.
fn normalize_path_lower_and_depth(path: &str) -> (String, u16) {
    let mut depth: u16 = 0;
    if path.is_ascii() {
        let mut out = Vec::with_capacity(path.len());
        for &b in path.as_bytes() {
            if b == b'\\' || b == b'/' {
                depth = depth.saturating_add(1);
                out.push(b'/');
            } else {
                out.push(b.to_ascii_lowercase());
            }
        }
        // SAFETY: input was valid ASCII, all bytes remain valid ASCII
        let s = unsafe { String::from_utf8_unchecked(out) };
        (s, depth)
    } else {
        let lower = path.to_lowercase();
        let mut out = String::with_capacity(lower.len());
        for ch in lower.chars() {
            if ch == '\\' || ch == '/' {
                depth = depth.saturating_add(1);
                out.push('/');
            } else {
                out.push(ch);
            }
        }
        (out, depth)
    }
}

// Precompute the part of a path token that is common to every record in a
// directory. A path match is either wholly in the directory, wholly in the
// name, or crosses the last separator at one possible byte offset.
enum DirectoryMatch {
    Found(usize),
    NameOnly,
    Crosses { offset: usize, split: usize },
    Missing,
}
impl DirectoryMatch {
    fn new(prefix: &str, token: &QueryToken) -> Self {
        let text = &token.text;
        if let Some(pos) = find_bytes(prefix.as_bytes(), text.as_bytes()) {
            return Self::Found(pos);
        }
        if token.match_path {
            if let Some(last) = text.rfind('/') {
                let split = last + 1;
                if prefix.ends_with(&text[..split]) {
                    return Self::Crosses {
                        offset: prefix.len() - split,
                        split,
                    };
                }
                return Self::Missing;
            }
        }
        Self::NameOnly
    }
}

struct IndexedEntry<'a> {
    name: &'a str,
    lower: &'a str,
    prefix: &'a str,
    dir_hits: &'a [DirectoryMatch],
    depth: u16,
    is_dir: bool,
}
impl IndexedEntry<'_> {
    fn ext(&self) -> &str {
        if self.is_dir {
            return "";
        }
        // A leading dot by itself does not introduce an extension.
        match self.lower.rsplit_once('.') {
            Some((stem, ext)) if !stem.is_empty() => ext,
            _ => "",
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct SearchEntryDto {
    name: String,
    path: String,
    parent_dir: String,
    is_dir: bool,
    ext: String,
    size: f64,
    modified_ms: f64,
    score: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct SearchResponseDto {
    query: String,
    entries: Vec<SearchEntryDto>,
    total_matches: usize,
    indexed_count: usize,
    indexing: bool,
    build_mode: String,
    duration_ms: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct IndexStatusDto {
    index_path: String,
    index_algorithm: String,
    dir_node_count: usize,
    gram_bucket_count: usize,
    ready: bool,
    indexing: bool,
    build_mode: String,
    last_build_mode: String,
    has_full_index: bool,
    indexed_count: usize,
    scanned_count: usize,
    scanned_dirs: usize,
    reused_dirs: usize,
    changed_dirs: usize,
    added_count: usize,
    updated_count: usize,
    removed_count: usize,
    roots: Vec<String>,
    last_duration_ms: f64,
    last_build_at: u64,
    last_full_build_at: u64,
    next_scheduled_build_at: u64,
    daily_auto_enabled: bool,
    daily_interval_hours: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

fn read_u8<R: Read>(r: &mut R) -> std::io::Result<u8> {
    let mut buf = [0u8; 1];
    r.read_exact(&mut buf)?;
    Ok(buf[0])
}

fn read_u32<R: Read>(r: &mut R) -> std::io::Result<u32> {
    let mut buf = [0u8; 4];
    r.read_exact(&mut buf)?;
    Ok(u32::from_le_bytes(buf))
}

fn read_u64<R: Read>(r: &mut R) -> std::io::Result<u64> {
    let mut buf = [0u8; 8];
    r.read_exact(&mut buf)?;
    Ok(u64::from_le_bytes(buf))
}

fn read_f64<R: Read>(r: &mut R) -> std::io::Result<f64> {
    let mut buf = [0u8; 8];
    r.read_exact(&mut buf)?;
    Ok(f64::from_le_bytes(buf))
}

fn read_str<R: Read>(r: &mut R) -> std::io::Result<String> {
    let len = read_u32(r)? as usize;
    if len > MAX_STRING_BYTES {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "String field exceeds safety limit",
        ));
    }
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf)?;
    Ok(String::from_utf8_lossy(&buf).into_owned())
}

fn skip_str<R: Read>(r: &mut R, scratch: &mut Vec<u8>) -> std::io::Result<()> {
    let len = read_u32(r)? as usize;
    if len > MAX_STRING_BYTES {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "String field exceeds safety limit",
        ));
    }
    scratch.resize(len, 0);
    r.read_exact(scratch)
}

struct FileSearchEngine {
    writer: Mutex<()>,
    reader: Mutex<Option<(PathBuf, rusqlite::Connection)>>,
    gram_bucket_count: AtomicUsize,
    gram_ready: AtomicBool,
    workers: Mutex<Vec<thread::JoinHandle<()>>>,
    roots: RwLock<Vec<String>>,
    configured_roots: RwLock<Option<Vec<String>>>,
    legacy_index: RwLock<Option<PathBuf>>,
    dir_node_count: AtomicUsize,
    storage_dir: RwLock<PathBuf>,
    ready: AtomicBool,
    indexing: AtomicBool,
    has_full_index: AtomicBool,
    daily_auto_enabled: AtomicBool,
    stopping: AtomicBool,
    build_mode: AtomicU8,
    last_build_mode: AtomicU8,
    indexed_count: AtomicUsize,
    scanned_count: AtomicUsize,
    scanned_dirs: AtomicUsize,
    reused_dirs: AtomicUsize,
    changed_dirs: AtomicUsize,
    added_count: AtomicUsize,
    updated_count: AtomicUsize,
    removed_count: AtomicUsize,
    last_duration_ms: RwLock<f64>,
    last_build_at: AtomicU64,
    last_full_build_at: AtomicU64,
    next_scheduled_build_at: AtomicU64,
    last_error: RwLock<Option<String>>,
    generation: AtomicU64,
    search_seq: AtomicU64,
    scheduler_started: AtomicBool,
    scheduler_stop: Arc<(Mutex<bool>, Condvar)>,
}

impl FileSearchEngine {
    fn new() -> Self {
        Self {
            writer: Mutex::new(()),
            reader: Mutex::new(None),
            gram_bucket_count: AtomicUsize::new(0),
            gram_ready: AtomicBool::new(false),
            workers: Mutex::new(Vec::new()),
            roots: RwLock::new(Vec::new()),
            configured_roots: RwLock::new(None),
            legacy_index: RwLock::new(None),
            dir_node_count: AtomicUsize::new(0),
            storage_dir: RwLock::new(resolve_storage_dir("")),
            ready: AtomicBool::new(false),
            indexing: AtomicBool::new(false),
            has_full_index: AtomicBool::new(false),
            daily_auto_enabled: AtomicBool::new(true),
            stopping: AtomicBool::new(false),
            build_mode: AtomicU8::new(MODE_IDLE),
            last_build_mode: AtomicU8::new(MODE_IDLE),
            indexed_count: AtomicUsize::new(0),
            scanned_count: AtomicUsize::new(0),
            scanned_dirs: AtomicUsize::new(0),
            reused_dirs: AtomicUsize::new(0),
            changed_dirs: AtomicUsize::new(0),
            added_count: AtomicUsize::new(0),
            updated_count: AtomicUsize::new(0),
            removed_count: AtomicUsize::new(0),
            last_duration_ms: RwLock::new(0.0),
            last_build_at: AtomicU64::new(0),
            last_full_build_at: AtomicU64::new(0),
            next_scheduled_build_at: AtomicU64::new(0),
            last_error: RwLock::new(None),
            generation: AtomicU64::new(0),
            search_seq: AtomicU64::new(0),
            scheduler_started: AtomicBool::new(false),
            scheduler_stop: Arc::new((Mutex::new(false), Condvar::new())),
        }
    }

    fn cache_file_path(&self) -> PathBuf {
        if let Some(path) = self
            .legacy_index
            .read()
            .unwrap()
            .as_ref()
            .filter(|p| p.is_file())
        {
            return path.clone();
        }
        let fallback = self
            .storage_dir
            .read()
            .unwrap()
            .join("index/file-index.idx");
        if fallback.is_file() {
            return fallback;
        }
        self.storage_dir
            .read()
            .map(|g| g.join(INDEX_CACHE_FILENAME))
            .unwrap_or_else(|_| resolve_storage_dir("").join(INDEX_CACHE_FILENAME))
    }

    fn recompute_next_schedule(&self) {
        if !self.daily_auto_enabled.load(Ordering::Relaxed) {
            self.next_scheduled_build_at.store(0, Ordering::Relaxed);
            return;
        }
        let last = self.last_build_at.load(Ordering::Relaxed);
        if last > 0 {
            self.next_scheduled_build_at
                .store(last.saturating_add(DAILY_INTERVAL_MS), Ordering::Relaxed);
        } else {
            self.next_scheduled_build_at.store(0, Ordering::Relaxed);
        }
    }

    fn update_runtime_config(&self, custom_roots: Option<Vec<String>>, daily_auto: Option<bool>) {
        if let Some(enabled) = daily_auto {
            self.daily_auto_enabled.store(enabled, Ordering::SeqCst);
            self.recompute_next_schedule();
        }
        if let Ok(mut guard) = self.configured_roots.write() {
            *guard = custom_roots;
        }
    }

    fn status(&self) -> IndexStatusDto {
        let roots = self.roots.read().map(|g| g.clone()).unwrap_or_default();
        let last_duration_ms = self.last_duration_ms.read().map(|g| *g).unwrap_or(0.0);
        let error = self.last_error.read().ok().and_then(|g| g.clone());
        let daily_auto_enabled = self.daily_auto_enabled.load(Ordering::Relaxed);
        let last_build_at = self.last_build_at.load(Ordering::Relaxed);
        let next_scheduled_build_at = if daily_auto_enabled {
            self.next_scheduled_build_at.load(Ordering::Relaxed)
        } else {
            0
        };
        IndexStatusDto {
            ready: self.ready.load(Ordering::Relaxed),
            indexing: self.indexing.load(Ordering::Relaxed),
            build_mode: mode_to_str(self.build_mode.load(Ordering::Relaxed)).to_string(),
            last_build_mode: last_mode_to_str(self.last_build_mode.load(Ordering::Relaxed))
                .to_string(),
            has_full_index: self.has_full_index.load(Ordering::Relaxed),
            index_path: self
                .storage_dir
                .read()
                .unwrap()
                .join(store::DB)
                .to_string_lossy()
                .into_owned(),
            index_algorithm: "SQLite trigram + directory blocks".into(),
            dir_node_count: self.dir_node_count.load(Ordering::Relaxed),
            gram_bucket_count: self.gram_bucket_count.load(Ordering::Relaxed),
            indexed_count: self.indexed_count.load(Ordering::Relaxed),
            scanned_count: self.scanned_count.load(Ordering::Relaxed),
            scanned_dirs: self.scanned_dirs.load(Ordering::Relaxed),
            reused_dirs: self.reused_dirs.load(Ordering::Relaxed),
            changed_dirs: self.changed_dirs.load(Ordering::Relaxed),
            added_count: self.added_count.load(Ordering::Relaxed),
            updated_count: self.updated_count.load(Ordering::Relaxed),
            removed_count: self.removed_count.load(Ordering::Relaxed),
            roots,
            last_duration_ms,
            last_build_at,
            last_full_build_at: self.last_full_build_at.load(Ordering::Relaxed),
            next_scheduled_build_at,
            daily_auto_enabled,
            daily_interval_hours: DAILY_INTERVAL_HOURS,
            error,
        }
    }

    fn spawn_worker(&self, task: impl FnOnce() + Send + 'static) {
        let mut workers = self.workers.lock().unwrap();
        if !self.stopping.load(Ordering::SeqCst) {
            workers.retain(|w| !w.is_finished());
            workers.push(thread::spawn(task));
        }
    }

    fn stop(&self) {
        self.stopping.store(true, Ordering::SeqCst);
        self.generation.fetch_add(1, Ordering::SeqCst);
        self.search_seq.fetch_add(1, Ordering::SeqCst);
        self.indexing.store(false, Ordering::SeqCst);
        self.build_mode.store(MODE_IDLE, Ordering::SeqCst);
        if let Ok(mut stopped) = self.scheduler_stop.0.lock() {
            *stopped = true;
            self.scheduler_stop.1.notify_all();
        }
        // The host may unload the dynamic library as soon as deactivate returns.
        let handles = std::mem::take(&mut *self.workers.lock().unwrap());
        for handle in handles {
            let _ = handle.join();
        }
        if let Ok(mut guard) = self.reader.lock() {
            *guard = None;
        }
        self.scheduler_started.store(false, Ordering::SeqCst);
    }

    fn bootstrap(
        self: &Arc<Self>,
        storage_dir_raw: &str,
        custom_roots: Option<Vec<String>>,
        daily_auto_enabled: bool,
    ) {
        self.stopping.store(false, Ordering::SeqCst);
        let storage_dir = resolve_storage_dir(storage_dir_raw);
        if let Ok(mut guard) = self.storage_dir.write() {
            *guard = storage_dir;
        }
        if let Ok(mut guard) = self.configured_roots.write() {
            *guard = custom_roots.clone();
        }
        self.daily_auto_enabled
            .store(daily_auto_enabled, Ordering::SeqCst);

        if let Ok(mut stopped) = self.scheduler_stop.0.lock() {
            *stopped = false;
        }

        // Start daily background scheduler (runs at most one incremental build per 24h)
        if !self.scheduler_started.swap(true, Ordering::SeqCst) {
            let eng_sched = Arc::clone(self);
            self.spawn_worker(move || {
                eng_sched.run_daily_scheduler();
            });
        }

        let init = Arc::clone(self);
        let gen = self.generation.fetch_add(1, Ordering::SeqCst) + 1;
        self.indexing.store(true, Ordering::SeqCst);
        self.spawn_worker(move || {
            let _guard = init.writer.lock().unwrap();
            let loaded = store::load(&init, gen);
            if init.generation.load(Ordering::SeqCst) != gen {
                return;
            }
            match loaded {
                Ok(Some(summary)) => {
                    let desired: Vec<_> = resolve_scan_roots(custom_roots.clone())
                        .iter()
                        .map(|p| p.to_string_lossy().into_owned())
                        .collect();
                    let changed = summary.roots != desired;
                    init.publish(summary);
                    if changed {
                        init.start_incremental_index(custom_roots, false);
                    } else {
                        init.maybe_trigger_daily_incremental(custom_roots);
                    }
                }
                result => {
                    if let Err(err) = result {
                        eprintln!("Cannot restore file search cache: {err}");
                    }
                    init.indexing.store(false, Ordering::SeqCst);
                    init.start_full_index(custom_roots, true);
                }
            }
        });
    }

    fn publish(&self, s: store::Summary) {
        *self.roots.write().unwrap() = s.roots;
        *self.last_duration_ms.write().unwrap() = s.elapsed;
        self.dir_node_count.store(s.dirs, Ordering::Relaxed);
        self.gram_bucket_count.store(s.grams, Ordering::Relaxed);
        self.gram_ready.store(s.gram_version >= store::GRAM_VERSION, Ordering::Release);
        self.indexed_count.store(s.count, Ordering::SeqCst);
        self.scanned_count.store(s.count, Ordering::SeqCst);
        self.added_count.store(s.added, Ordering::SeqCst);
        self.updated_count.store(s.updated, Ordering::SeqCst);
        self.removed_count.store(s.removed, Ordering::SeqCst);
        self.last_full_build_at.store(s.full, Ordering::SeqCst);
        self.last_build_at.store(s.last, Ordering::SeqCst);
        self.last_build_mode.store(s.mode, Ordering::SeqCst);
        self.has_full_index.store(true, Ordering::SeqCst);
        self.recompute_next_schedule();
        self.ready.store(true, Ordering::SeqCst);
        self.build_mode.store(MODE_IDLE, Ordering::SeqCst);
        self.indexing.store(false, Ordering::SeqCst);
    }

    fn maybe_trigger_daily_incremental(self: &Arc<Self>, custom_roots: Option<Vec<String>>) {
        if self.stopping.load(Ordering::SeqCst)
            || self.indexing.load(Ordering::SeqCst)
            || !self.has_full_index.load(Ordering::SeqCst)
        {
            return;
        }
        if !self.daily_auto_enabled.load(Ordering::Relaxed) {
            return;
        }
        let last = self.last_build_at.load(Ordering::Relaxed);
        let now = now_epoch_ms();
        if now.saturating_sub(last) >= DAILY_INTERVAL_MS {
            let _ = self.start_incremental_index(custom_roots, false);
        }
    }

    fn run_daily_scheduler(self: &Arc<Self>) {
        loop {
            let stopped = {
                let Ok(guard) = self.scheduler_stop.0.lock() else {
                    break;
                };
                if *guard || self.stopping.load(Ordering::Relaxed) {
                    true
                } else {
                    match self
                        .scheduler_stop
                        .1
                        .wait_timeout(guard, Duration::from_secs(SCHEDULER_CHECK_SECS))
                    {
                        Ok((g, _)) => *g || self.stopping.load(Ordering::Relaxed),
                        Err(_) => true,
                    }
                }
            };
            if stopped {
                break;
            }
            let custom_roots = self.configured_roots.read().ok().and_then(|g| g.clone());
            self.maybe_trigger_daily_incremental(custom_roots);
        }
    }

    fn start_incremental_index(
        self: &Arc<Self>,
        explicit_roots: Option<Vec<String>>,
        force: bool,
    ) -> IndexStatusDto {
        let mode = if self.has_full_index.load(Ordering::SeqCst) {
            MODE_INCREMENTAL
        } else {
            MODE_FULL
        };
        self.start_scan(explicit_roots, force, mode)
    }

    fn start_full_index(
        self: &Arc<Self>,
        roots: Option<Vec<String>>,
        force: bool,
    ) -> IndexStatusDto {
        self.start_scan(roots, force, MODE_FULL)
    }

    fn start_scan(
        self: &Arc<Self>,
        roots: Option<Vec<String>>,
        force: bool,
        mode: u8,
    ) -> IndexStatusDto {
        if self.stopping.load(Ordering::SeqCst)
            || (!force && self.indexing.swap(true, Ordering::SeqCst))
        {
            return self.status();
        }
        let roots =
            resolve_scan_roots(roots.or_else(|| self.configured_roots.read().unwrap().clone()));
        let gen = self.generation.fetch_add(1, Ordering::SeqCst) + 1;
        self.indexing.store(true, Ordering::SeqCst);
        self.build_mode.store(mode, Ordering::SeqCst);
        for n in [
            &self.scanned_count,
            &self.scanned_dirs,
            &self.reused_dirs,
            &self.changed_dirs,
            &self.added_count,
            &self.updated_count,
            &self.removed_count,
        ] {
            n.store(0, Ordering::Relaxed);
        }
        *self.last_error.write().unwrap() = None;
        let engine = self.clone();
        self.spawn_worker(move || {
            let _guard = engine.writer.lock().unwrap();
            if gen != engine.generation.load(Ordering::SeqCst) {
                return;
            }
            let result = store::scan(&engine, roots, gen, mode);
            if gen != engine.generation.load(Ordering::SeqCst) {
                return;
            }
            match result {
                Ok(summary) => engine.publish(summary),
                Err(err) => {
                    *engine.last_error.write().unwrap() = Some(err.to_string());
                    engine.build_mode.store(MODE_IDLE, Ordering::SeqCst);
                    engine.indexing.store(false, Ordering::SeqCst);
                }
            }
        });
        self.status()
    }

    fn search(&self, query: &str, limit: usize) -> SearchResponseDto {
        let started = Instant::now();
        let my_seq = self.search_seq.fetch_add(1, Ordering::Relaxed) + 1;
        let trimmed = query.trim();
        let indexed_count = self.indexed_count.load(Ordering::Relaxed);
        let indexing = self.indexing.load(Ordering::Relaxed);
        let build_mode = mode_to_str(self.build_mode.load(Ordering::Relaxed)).to_string();

        if trimmed.is_empty() {
            return SearchResponseDto {
                query: query.to_string(),
                entries: Vec::new(),
                total_matches: 0,
                indexed_count,
                indexing,
                build_mode,
                duration_ms: started.elapsed().as_secs_f64() * 1000.0,
            };
        }

        let parsed = parse_query(trimmed);
        let max_results = limit.clamp(1, 500);

        let (entries, total_matches) = if indexed_count == 0 {
            (vec![], 0)
        } else {
            store::search(self, &parsed, max_results, my_seq).unwrap_or_else(|err| {
                *self.last_error.write().unwrap() = Some(err.to_string());
                (vec![], 0)
            })
        };
        SearchResponseDto {
            query: query.to_string(),
            entries,
            total_matches,
            indexed_count,
            indexing: self.indexing.load(Ordering::Relaxed),
            build_mode: mode_to_str(self.build_mode.load(Ordering::Relaxed)).to_string(),
            duration_ms: started.elapsed().as_secs_f64() * 1000.0,
        }
    }
}

#[cfg(target_os = "linux")]
fn should_skip_virtual_mount(path: &Path) -> bool {
    let s = path.to_string_lossy();
    s == "/proc" || s == "/sys" || s == "/dev" || s == "/run"
}

#[cfg(target_os = "macos")]
fn should_skip_virtual_mount(path: &Path) -> bool {
    let s = path.to_string_lossy();
    s == "/dev" || s == "/System/Volumes/Data"
}

#[cfg(target_os = "windows")]
fn should_skip_virtual_mount(path: &Path) -> bool {
    let lower = path.to_string_lossy().to_ascii_lowercase();
    let trimmed = lower.trim_end_matches(|c| c == '\\' || c == '/');
    if let Some(name) = path.file_name().and_then(|s| s.to_str()) {
        let name_lower = name.to_ascii_lowercase();
        if name_lower == "$recycle.bin"
            || name_lower == "system volume information"
            || name_lower == "$windows.~bt"
            || name_lower == "$windows.~ws"
        {
            return true;
        }
    }
    trimmed.ends_with("\\windows\\winsxs")
        || trimmed.ends_with("\\windows\\softwaredistribution")
        || trimmed.ends_with("\\windows\\installer")
        || trimmed.ends_with("\\windows\\servicing")
        || trimmed.ends_with("\\windows\\temp")
        || trimmed.ends_with("\\programdata\\package cache")
}

#[cfg(not(any(target_os = "windows", target_os = "macos", target_os = "linux")))]
fn should_skip_virtual_mount(_path: &Path) -> bool {
    false
}

fn resolve_scan_roots(custom_roots: Option<Vec<String>>) -> Vec<PathBuf> {
    if let Some(roots) = custom_roots {
        let valid: Vec<PathBuf> = roots
            .into_iter()
            .map(|s| PathBuf::from(s.trim()))
            .filter(|p| !p.as_os_str().is_empty() && p.exists())
            .collect();
        if !valid.is_empty() {
            return valid;
        }
    }

    #[cfg(target_os = "windows")]
    {
        let mut drives = Vec::new();
        for letter in b'A'..=b'Z' {
            let root = PathBuf::from(format!("{}:\\", letter as char));
            if root.exists() && fs::read_dir(&root).is_ok() {
                drives.push(root);
            }
        }
        if !drives.is_empty() {
            return drives;
        }
        if let Ok(profile) = std::env::var("USERPROFILE") {
            let p = PathBuf::from(profile);
            if p.exists() {
                return vec![p];
            }
        }
        vec![PathBuf::from("C:\\")]
    }

    #[cfg(not(target_os = "windows"))]
    {
        vec![PathBuf::from("/")]
    }
}

struct ParsedQuery {
    only_dirs: bool,
    only_files: bool,
    exts: Vec<String>,
    tokens: Vec<QueryToken>,
}

struct QueryToken {
    text: String,
    match_path: bool,
}

fn parse_query(raw: &str) -> ParsedQuery {
    let mut only_dirs = false;
    let mut only_files = false;
    let mut exts = Vec::new();
    let mut tokens = Vec::new();

    for part in raw.split_whitespace() {
        let lower = to_lowercase_fast(part);
        if lower == "dir:" || lower == "folder:" {
            only_dirs = true;
            continue;
        }
        if let Some(rest) = lower
            .strip_prefix("dir:")
            .or_else(|| lower.strip_prefix("folder:"))
        {
            only_dirs = true;
            if !rest.is_empty() {
                let match_path = rest.contains('/') || rest.contains('\\');
                tokens.push(QueryToken {
                    match_path,
                    text: if match_path {
                        rest.replace('\\', "/")
                    } else {
                        rest.to_string()
                    },
                });
            }
            continue;
        }
        if lower == "file:" {
            only_files = true;
            continue;
        }
        if let Some(rest) = lower.strip_prefix("file:") {
            only_files = true;
            if !rest.is_empty() {
                let match_path = rest.contains('/') || rest.contains('\\');
                tokens.push(QueryToken {
                    match_path,
                    text: if match_path {
                        rest.replace('\\', "/")
                    } else {
                        rest.to_string()
                    },
                });
            }
            continue;
        }
        if let Some(rest) = lower.strip_prefix("ext:") {
            for ext in rest.split(';').filter(|s| !s.is_empty()) {
                exts.push(ext.trim_start_matches('.').to_string());
            }
            continue;
        }
        if let Some(rest) = lower.strip_prefix("*.") {
            if !rest.is_empty() && !rest.contains('*') {
                exts.push(rest.to_string());
                continue;
            }
        }
        if let Some(rest) = lower.strip_prefix("path:") {
            if !rest.is_empty() {
                tokens.push(QueryToken {
                    text: rest.replace('\\', "/"),
                    match_path: true,
                });
            }
            continue;
        }
        let cleaned = lower.replace('*', "");
        if !cleaned.is_empty() {
            let match_path = cleaned.contains('/') || cleaned.contains('\\');
            tokens.push(QueryToken {
                match_path,
                text: if match_path {
                    cleaned.replace('\\', "/")
                } else {
                    cleaned
                },
            });
        }
    }

    ParsedQuery {
        only_dirs,
        only_files,
        exts,
        tokens,
    }
}

/// Fast byte-level substring search (zero UTF-8 decoding overhead).
#[inline]
fn find_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    let n_len = needle.len();
    if n_len == 0 {
        return Some(0);
    }
    if n_len > haystack.len() {
        return None;
    }
    let first = needle[0];
    if n_len == 1 {
        return haystack.iter().position(|&b| b == first);
    }
    let last_idx = n_len - 1;
    let last = needle[last_idx];
    let limit = haystack.len() - n_len;
    let mut i = 0;
    while i <= limit {
        let Some(rel) = haystack[i..=limit].iter().position(|&b| b == first) else {
            return None;
        };
        let pos = i + rel;
        if haystack[pos + last_idx] == last && &haystack[pos..pos + n_len] == needle {
            return Some(pos);
        }
        i = pos + 1;
    }
    None
}

#[inline]
fn passes_filters(entry: &IndexedEntry, query: &ParsedQuery) -> bool {
    if query.only_dirs && !entry.is_dir {
        return false;
    }
    if query.only_files && entry.is_dir {
        return false;
    }
    if !query.exts.is_empty() {
        let ext = entry.ext();
        return !entry.is_dir && query.exts.iter().any(|e| e == ext);
    }
    true
}

/// Phase 1 fast scorer: exact, prefix, and byte-substring matching with ZERO heap allocations.
#[inline]
fn score_entry_fast(entry: &IndexedEntry, query: &ParsedQuery) -> Option<f64> {
    if query.tokens.is_empty() {
        return Some(if entry.is_dir { 55.0 } else { 50.0 });
    }

    let name_bytes = entry.lower.as_bytes();

    let mut total_score = 0.0;

    for (index, token) in query.tokens.iter().enumerate() {
        let needle = token.text.as_bytes();
        let token_score = if token.match_path {
            let pos = match entry.dir_hits[index] {
                DirectoryMatch::Found(pos) => pos,
                _ if cfg!(unix) && entry.lower.contains('\\') => {
                    let full = format!("{}{}", entry.prefix, entry.lower.replace('\\', "/"));
                    find_bytes(full.as_bytes(), needle)?
                }
                DirectoryMatch::NameOnly => entry.prefix.len() + find_bytes(name_bytes, needle)?,
                DirectoryMatch::Crosses { offset, split }
                    if name_bytes.starts_with(&needle[split..]) =>
                {
                    offset
                }
                _ => return None,
            };
            115.0 - (pos as f64).min(40.0) * 0.3
        } else if name_bytes == needle {
            240.0
        } else if name_bytes.starts_with(needle) {
            180.0
        } else if let Some(pos) = find_bytes(name_bytes, needle) {
            let boundary =
                pos == 0 || matches!(name_bytes[pos - 1], b'_' | b'-' | b' ' | b'.' | b'(' | b'[');
            (if boundary { 145.0 } else { 120.0 }) - (pos as f64).min(30.0) * 0.5
        } else if needle.len() >= 2 {
            // Only fall back to path substring when token has >= 2 bytes (avoids matching
            // every file under `C:/Users/...` on single-letter queries like `u` or `c`).
            // A plain token cannot cross a directory separator. The filename
            // already missed, so reuse the parent match for the entire block.
            let DirectoryMatch::Found(pos) = entry.dir_hits[index] else {
                return None;
            };
            62.0 - (pos as f64).min(40.0) * 0.25
        } else {
            return None;
        };
        total_score += token_score;
    }

    let length_bonus = 24.0 / (entry.name.len() as f64 + 8.0);
    let depth_penalty = (entry.depth as f64) * 0.35;
    Some(total_score + length_bonus - depth_penalty)
}

/// Phase 2 fallback scorer: filename-only subsequence fuzzy matching (never runs on full paths).
#[inline]
fn score_entry_name_fuzzy(entry: &IndexedEntry, query: &ParsedQuery) -> Option<f64> {
    let mut total_score = 0.0;
    for token in &query.tokens {
        let fuzzy = fuzzy_subsequence_score(entry.lower, &token.text)?;
        total_score += 75.0 + fuzzy;
    }
    let length_bonus = 24.0 / (entry.name.len() as f64 + 8.0);
    let depth_penalty = (entry.depth as f64) * 0.35;
    Some(total_score + length_bonus - depth_penalty)
}

fn fuzzy_subsequence_score(haystack: &str, needle: &str) -> Option<f64> {
    if haystack.len() < needle.len() || (haystack.len() == needle.len() && haystack != needle) {
        return None;
    }
    if haystack.is_ascii() && needle.is_ascii() {
        let hb = haystack.as_bytes();
        let nb = needle.as_bytes();
        let mut hi = 0usize;
        let mut consecutive = 0u32;
        let mut score = 0.0;
        let mut last_pos: Option<usize> = None;

        for &nc in nb {
            let rel = hb[hi..].iter().position(|&b| b == nc)?;
            let pos = hi + rel;
            hi = pos + 1;
            if let Some(prev) = last_pos {
                if pos == prev + 1 {
                    consecutive += 1;
                    score += 6.0 + (consecutive as f64).min(6.0);
                } else {
                    consecutive = 0;
                    score += 2.0 / ((pos - prev) as f64).sqrt();
                }
            } else {
                score += if pos == 0 { 10.0 } else { 3.0 };
            }
            last_pos = Some(pos);
        }
        return Some(score.min(45.0));
    }

    let mut h_chars = haystack.chars().enumerate();
    let mut consecutive = 0u32;
    let mut score = 0.0;
    let mut last_pos: Option<usize> = None;

    for nc in needle.chars() {
        let mut matched = None;
        for (idx, hc) in h_chars.by_ref() {
            if hc == nc {
                matched = Some(idx);
                break;
            }
        }
        let pos = matched?;
        if let Some(prev) = last_pos {
            if pos == prev + 1 {
                consecutive += 1;
                score += 6.0 + (consecutive as f64).min(6.0);
            } else {
                consecutive = 0;
                score += 2.0 / ((pos - prev) as f64).sqrt();
            }
        } else {
            score += if pos == 0 { 10.0 } else { 3.0 };
        }
        last_pos = Some(pos);
    }

    Some(score.min(45.0))
}

static ENGINE: OnceLock<Arc<FileSearchEngine>> = OnceLock::new();

fn engine() -> Arc<FileSearchEngine> {
    Arc::clone(ENGINE.get_or_init(|| Arc::new(FileSearchEngine::new())))
}

fn parse_custom_roots_setting(val: Option<Value>) -> Option<Vec<String>> {
    let v = val?;
    if let Some(arr) = v.as_array() {
        let list: Vec<String> = arr
            .iter()
            .filter_map(|x| x.as_str().map(|s| s.trim().to_string()))
            .filter(|s| !s.is_empty())
            .collect();
        return if list.is_empty() { None } else { Some(list) };
    }
    let s = v.as_str()?.trim().to_string();
    if s.is_empty() {
        return None;
    }
    let parts: Vec<String> = s
        .split([';', ','])
        .map(|p| p.trim().to_string())
        .filter(|p| !p.is_empty())
        .collect();
    if parts.is_empty() {
        None
    } else {
        Some(parts)
    }
}

fn parse_bool_setting(val: Option<Value>, default_val: bool) -> bool {
    val.and_then(|v| v.as_bool()).unwrap_or(default_val)
}

fn sync_settings_from_workspace(eng: &FileSearchEngine, workspace: &obox_ext_sdk::WorkspaceApi) {
    let custom_roots =
        parse_custom_roots_setting(workspace.get_configuration("fileSearch.customRoots"));
    let daily_auto = workspace
        .get_configuration("fileSearch.dailyAutoIncremental")
        .and_then(|v| v.as_bool());
    eng.update_runtime_config(custom_roots, daily_auto);
}

fn extract_build_args(args: &[Value]) -> (Option<String>, Option<Vec<String>>) {
    let Some(first) = args.first() else {
        return (None, None);
    };
    if let Some(obj) = first.as_object() {
        let mode = obj
            .get("mode")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_lowercase());
        let roots = obj
            .get("roots")
            .or_else(|| obj.get("customRoots"))
            .and_then(|v| parse_custom_roots_setting(Some(v.clone())));
        return (mode, roots);
    }
    if let Some(s) = first.as_str() {
        let lower = s.trim().to_lowercase();
        if lower == "incremental" || lower == "full" {
            let roots = args
                .get(1)
                .and_then(|v| parse_custom_roots_setting(Some(v.clone())));
            return (Some(lower), roots);
        }
    }
    (None, parse_custom_roots_setting(Some(first.clone())))
}

fn on_activate(context: &mut ExtensionContext, obox: &OboxApi) -> Result<Value, String> {
    let eng = engine();
    let custom_roots =
        parse_custom_roots_setting(obox.workspace.get_configuration("fileSearch.customRoots"));
    let daily_auto = parse_bool_setting(
        obox.workspace
            .get_configuration("fileSearch.dailyAutoIncremental"),
        true,
    );
    *eng.legacy_index.write().unwrap() = (!context.extension_path.is_empty())
        .then(|| PathBuf::from(&context.extension_path))
        .map(|p| p.join("index/file-index.idx"));
    eng.bootstrap(&context.global_storage_path, custom_roots, daily_auto);

    {
        let eng_search = Arc::clone(&eng);
        let d = obox
            .commands
            .register_command("fileSearch.search", move |args| {
                let query = args.first().and_then(Value::as_str).unwrap_or("");
                let limit = args
                    .get(1)
                    .and_then(Value::as_u64)
                    .map(|n| n as usize)
                    .unwrap_or(60);
                let res = eng_search.search(query, limit);
                serde_json::to_value(res).map_err(|e| e.to_string())
            });
        context.subscriptions.push(d);
    }

    {
        let eng_status = Arc::clone(&eng);
        let ws_status = obox.workspace.clone();
        let d = obox
            .commands
            .register_command("fileSearch.getStatus", move |_args| {
                sync_settings_from_workspace(&eng_status, &ws_status);
                let status = eng_status.status();
                serde_json::to_value(status).map_err(|e| e.to_string())
            });
        context.subscriptions.push(d);
    }

    {
        let eng_inc = Arc::clone(&eng);
        let ws_inc = obox.workspace.clone();
        let d = obox
            .commands
            .register_command("fileSearch.incrementalIndex", move |args| {
                sync_settings_from_workspace(&eng_inc, &ws_inc);
                let (_mode, explicit_roots) = extract_build_args(args);
                let status = eng_inc.start_incremental_index(explicit_roots, true);
                serde_json::to_value(status).map_err(|e| e.to_string())
            });
        context.subscriptions.push(d);
    }

    {
        let eng_rebuild = Arc::clone(&eng);
        let ws_rebuild = obox.workspace.clone();
        let d = obox
            .commands
            .register_command("fileSearch.rebuildIndex", move |args| {
                sync_settings_from_workspace(&eng_rebuild, &ws_rebuild);
                let (mode, explicit_roots) = extract_build_args(args);
                let status = if mode.as_deref() == Some("incremental") {
                    eng_rebuild.start_incremental_index(explicit_roots, true)
                } else {
                    eng_rebuild.start_full_index(explicit_roots, true)
                };
                serde_json::to_value(status).map_err(|e| e.to_string())
            });
        context.subscriptions.push(d);
    }

    {
        let env_api = obox.env.clone();
        let d = obox
            .commands
            .register_command("fileSearch.openPath", move |args| {
                if let Some(p) = args.first().and_then(Value::as_str) {
                    if !p.is_empty() {
                        env_api.open_path(p);
                        return Ok(json!({ "ok": true, "path": p }));
                    }
                }
                Ok(json!({ "ok": false, "error": "Missing path argument" }))
            });
        context.subscriptions.push(d);
    }

    {
        let env_api = obox.env.clone();
        let d = obox
            .commands
            .register_command("fileSearch.revealPath", move |args| {
                if let Some(p) = args.first().and_then(Value::as_str) {
                    if !p.is_empty() {
                        env_api.show_item_in_folder(p);
                        return Ok(json!({ "ok": true, "path": p }));
                    }
                }
                Ok(json!({ "ok": false, "error": "Missing path argument" }))
            });
        context.subscriptions.push(d);
    }

    {
        let apps_api = obox.apps.clone();
        let d = obox
            .commands
            .register_command("fileSearch.openApp", move |_args| {
                apps_api.open("file-search", None);
                Ok(json!({ "ok": true }))
            });
        context.subscriptions.push(d);
    }

    let provider_disp = obox
        .search
        .register_search_provider(&SearchProviderRegistration {
            id: "file-search.provider".to_string(),
            title: context.l10n.t("provider.title"),
            placeholder: Some(context.l10n.t("provider.placeholder")),
            search_command: "fileSearch.search".to_string(),
            open_command: Some("fileSearch.openPath".to_string()),
            reveal_command: Some("fileSearch.revealPath".to_string()),
            status_command: Some("fileSearch.getStatus".to_string()),
            incremental_command: Some("fileSearch.incrementalIndex".to_string()),
            rebuild_command: Some("fileSearch.rebuildIndex".to_string()),
            priority: Some(100),
        });
    context.subscriptions.push(provider_disp);

    context.logger.info(
        "Rust file-search extension activated (first-run full index + daily background incremental indexing).",
    );

    Ok(json!({
        "indexPath":eng.storage_dir.read().unwrap().join(store::DB).to_string_lossy(),"providerId": "file-search.provider",
        "ready": true
    }))
}

fn on_deactivate() {
    if let Some(eng) = ENGINE.get() {
        eng.stop();
    }
}

#[no_mangle]
pub extern "C" fn obox_ext_abi_version() -> u32 {
    OBOX_EXT_ABI_VERSION
}

#[no_mangle]
pub unsafe extern "C" fn activate(
    ctx_json: *const std::os::raw::c_char,
    vtable: OboxHostVTable,
) -> *mut std::os::raw::c_char {
    unsafe { obox_ext_sdk::dispatch_activate(ctx_json, vtable, on_activate) }
}

#[no_mangle]
pub unsafe extern "C" fn deactivate() -> *mut std::os::raw::c_char {
    unsafe { obox_ext_sdk::dispatch_deactivate(on_deactivate) }
}

#[no_mangle]
pub unsafe extern "C" fn obox_ext_invoke_command(
    cmd_id: *const std::os::raw::c_char,
    args_json: *const std::os::raw::c_char,
) -> *mut std::os::raw::c_char {
    unsafe { obox_ext_sdk::dispatch_invoke_command(cmd_id, args_json) }
}

#[no_mangle]
pub unsafe extern "C" fn obox_ext_free_string(ptr: *mut std::os::raw::c_char) {
    unsafe { obox_ext_sdk::free_c_string(ptr) };
}
