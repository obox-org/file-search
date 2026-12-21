use obox_ext_sdk::{
    ExtensionContext, OboxApi, OboxHostVTable, SearchProviderRegistration, OBOX_EXT_ABI_VERSION,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{HashMap, VecDeque};
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock, RwLock};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const MAX_INDEX_ENTRIES: usize = 10_000_000;
const MAX_SCAN_DEPTH: usize = 64;
const FLUSH_BATCH_SIZE: usize = 8_192;
const DAILY_INTERVAL_HOURS: u64 = 24;
const DAILY_INTERVAL_MS: u64 = DAILY_INTERVAL_HOURS * 60 * 60 * 1000;
const SCHEDULER_CHECK_SECS: u64 = 60;
const INDEX_CACHE_FILENAME: &str = "file-index-v1.bin";
const INDEX_MAGIC_V1: &[u8; 8] = b"OBOXIDX1";
const INDEX_MAGIC_V2: &[u8; 8] = b"OBOXIDX2";
const INDEX_FORMAT_VERSION_V1: u32 = 1;
const INDEX_FORMAT_VERSION_V2: u32 = 2;
const MAX_STRING_BYTES: usize = 64 * 1024;
const SEARCH_CANCEL_STRIDE: usize = 4_096;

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
    if let (Some(drive), Some(path)) = (std::env::var_os("HOMEDRIVE"), std::env::var_os("HOMEPATH")) {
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
            return home.join("obox").join("storage").join("file-search.community");
        }
    } else if !trimmed.is_empty() {
        return PathBuf::from(trimmed);
    }

    if let Some(home) = user_home_dir() {
        return home.join("obox").join("storage").join("file-search.community");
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

/// Zero-allocation slice helper to obtain the parent directory of an indexed path.
fn parent_dir_slice(path: &str) -> &str {
    let trimmed = path.trim_end_matches(['\\', '/']);
    let Some(pos) = trimmed.rfind(['\\', '/']) else {
        return "";
    };
    if pos == 0 {
        return &path[..1];
    }
    // Preserve Windows drive root `C:\`
    let bytes = trimmed.as_bytes();
    if pos == 2 && bytes[1] == b':' {
        return &path[..=pos];
    }
    &trimmed[..pos]
}

#[derive(Clone)]
struct IndexedEntry {
    name: String,
    name_lower: String,
    path: String,
    path_lower: String,
    ext: String,
    size: u64,
    modified_ms: u64,
    depth: u16,
    is_dir: bool,
}

impl IndexedEntry {
    fn from_raw(
        name: String,
        path: String,
        is_dir: bool,
        ext: String,
        size: u64,
        modified_ms: u64,
    ) -> Self {
        let name_lower = to_lowercase_fast(&name);
        let (path_lower, depth) = normalize_path_lower_and_depth(&path);
        Self {
            name,
            name_lower,
            path,
            path_lower,
            ext,
            size,
            modified_ms,
            depth,
            is_dir,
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

struct PersistedIndex {
    last_full_build_ms: u64,
    last_build_ms: u64,
    last_build_mode: u8,
    last_duration_ms: f64,
    last_added: usize,
    last_updated: usize,
    last_removed: usize,
    roots: Vec<String>,
    dir_mtimes: HashMap<String, u64>,
    entries: Vec<IndexedEntry>,
}

struct PersistedMeta<'a> {
    last_full_build_ms: u64,
    last_build_ms: u64,
    last_build_mode: u8,
    last_duration_ms: f64,
    last_added: usize,
    last_updated: usize,
    last_removed: usize,
    roots: &'a [String],
    dir_mtimes: &'a HashMap<String, u64>,
    entries: &'a [IndexedEntry],
}

fn write_u8<W: Write>(w: &mut W, v: u8) -> std::io::Result<()> {
    w.write_all(&[v])
}

fn write_u32<W: Write>(w: &mut W, v: u32) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_u64<W: Write>(w: &mut W, v: u64) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_f64<W: Write>(w: &mut W, v: f64) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_str<W: Write>(w: &mut W, s: &str) -> std::io::Result<()> {
    let bytes = s.as_bytes();
    let len = bytes.len().min(MAX_STRING_BYTES) as u32;
    write_u32(w, len)?;
    w.write_all(&bytes[..len as usize])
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

fn save_index_to_disk(cache_path: &Path, snapshot: &PersistedMeta<'_>) -> Result<(), String> {
    if let Some(parent) = cache_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create storage dir failed: {e}"))?;
    }
    let tmp_path = cache_path.with_extension("bin.tmp");
    {
        let file = File::create(&tmp_path).map_err(|e| format!("create temp index failed: {e}"))?;
        let mut w = BufWriter::with_capacity(512 * 1024, file);
        w.write_all(INDEX_MAGIC_V2).map_err(|e| e.to_string())?;
        write_u32(&mut w, INDEX_FORMAT_VERSION_V2).map_err(|e| e.to_string())?;
        write_u64(&mut w, snapshot.last_full_build_ms).map_err(|e| e.to_string())?;
        write_u64(&mut w, snapshot.last_build_ms).map_err(|e| e.to_string())?;
        write_u8(&mut w, snapshot.last_build_mode).map_err(|e| e.to_string())?;
        write_f64(&mut w, snapshot.last_duration_ms).map_err(|e| e.to_string())?;
        write_u64(&mut w, snapshot.last_added as u64).map_err(|e| e.to_string())?;
        write_u64(&mut w, snapshot.last_updated as u64).map_err(|e| e.to_string())?;
        write_u64(&mut w, snapshot.last_removed as u64).map_err(|e| e.to_string())?;

        write_u32(&mut w, snapshot.roots.len() as u32).map_err(|e| e.to_string())?;
        for root in snapshot.roots {
            write_str(&mut w, root).map_err(|e| e.to_string())?;
        }

        write_u32(&mut w, snapshot.dir_mtimes.len() as u32).map_err(|e| e.to_string())?;
        for (dir, mtime) in snapshot.dir_mtimes {
            write_str(&mut w, dir).map_err(|e| e.to_string())?;
            write_u64(&mut w, *mtime).map_err(|e| e.to_string())?;
        }

        write_u32(&mut w, snapshot.entries.len() as u32).map_err(|e| e.to_string())?;
        for entry in snapshot.entries {
            write_str(&mut w, &entry.name).map_err(|e| e.to_string())?;
            write_str(&mut w, &entry.path).map_err(|e| e.to_string())?;
            write_u8(&mut w, if entry.is_dir { 1 } else { 0 }).map_err(|e| e.to_string())?;
            write_str(&mut w, &entry.ext).map_err(|e| e.to_string())?;
            write_u64(&mut w, entry.size).map_err(|e| e.to_string())?;
            write_u64(&mut w, entry.modified_ms).map_err(|e| e.to_string())?;
        }

        w.flush().map_err(|e| e.to_string())?;
    }

    if fs::rename(&tmp_path, cache_path).is_err() {
        let _ = fs::remove_file(cache_path);
        fs::rename(&tmp_path, cache_path)
            .map_err(|e| format!("replace index cache failed: {e}"))?;
    }
    Ok(())
}

struct RawDiskEntry {
    name: String,
    path: String,
    is_dir: bool,
    ext: String,
    size: u64,
    modified_ms: u64,
}

fn load_index_from_disk(cache_path: &Path, cancel_flag: &AtomicBool) -> Option<PersistedIndex> {
    let file = File::open(cache_path).ok()?;
    let mut r = BufReader::with_capacity(512 * 1024, file);

    let mut magic = [0u8; 8];
    r.read_exact(&mut magic).ok()?;
    let version = read_u32(&mut r).ok()?;
    let is_v1 = &magic == INDEX_MAGIC_V1 && version == INDEX_FORMAT_VERSION_V1;
    let is_v2 = &magic == INDEX_MAGIC_V2 && version == INDEX_FORMAT_VERSION_V2;
    if !is_v1 && !is_v2 {
        return None;
    }

    let last_full_build_ms = read_u64(&mut r).ok()?;
    let last_build_ms = read_u64(&mut r).ok()?;
    let last_build_mode = read_u8(&mut r).ok()?;
    let last_duration_ms = read_f64(&mut r).ok()?;
    let last_added = read_u64(&mut r).ok()? as usize;
    let last_updated = read_u64(&mut r).ok()? as usize;
    let last_removed = read_u64(&mut r).ok()? as usize;

    let roots_len = read_u32(&mut r).ok()? as usize;
    if roots_len > 4096 {
        return None;
    }
    let mut roots = Vec::with_capacity(roots_len);
    for _ in 0..roots_len {
        roots.push(read_str(&mut r).ok()?);
    }

    let dirs_len = read_u32(&mut r).ok()? as usize;
    if dirs_len > MAX_INDEX_ENTRIES {
        return None;
    }
    let mut dir_mtimes = HashMap::with_capacity(dirs_len);
    for _ in 0..dirs_len {
        let dir = read_str(&mut r).ok()?;
        let mtime = read_u64(&mut r).ok()?;
        dir_mtimes.insert(dir, mtime);
    }

    let entries_len = read_u32(&mut r).ok()? as usize;
    if entries_len > MAX_INDEX_ENTRIES {
        return None;
    }

    let mut raw_entries = Vec::with_capacity(entries_len);
    let mut skip_buf = Vec::new();
    for i in 0..entries_len {
        if i & 0x3FFF == 0 && cancel_flag.load(Ordering::Relaxed) {
            return None;
        }
        let name = read_str(&mut r).ok()?;
        let path = read_str(&mut r).ok()?;
        if is_v1 {
            skip_str(&mut r, &mut skip_buf).ok()?;
        }
        let is_dir = read_u8(&mut r).ok()? != 0;
        let ext = read_str(&mut r).ok()?;
        let size = read_u64(&mut r).ok()?;
        let modified_ms = read_u64(&mut r).ok()?;
        raw_entries.push(RawDiskEntry {
            name,
            path,
            is_dir,
            ext,
            size,
            modified_ms,
        });
    }

    if cancel_flag.load(Ordering::Relaxed) {
        return None;
    }

    // Parallelize ASCII/UTF-8 lowercasing & path normalization across worker threads
    // without initializing any immortal global thread pool.
    let worker_count = thread::available_parallelism()
        .map(|n| n.get().clamp(2, 6))
        .unwrap_or(4);
    let entries = if raw_entries.len() < 16_384 || worker_count <= 1 {
        raw_entries
            .into_iter()
            .map(|e| IndexedEntry::from_raw(e.name, e.path, e.is_dir, e.ext, e.size, e.modified_ms))
            .collect()
    } else {
        let total = raw_entries.len();
        let chunk_size = total.div_ceil(worker_count);
        let mut chunks: Vec<Vec<RawDiskEntry>> = Vec::with_capacity(worker_count);
        let mut iter = raw_entries.into_iter();
        loop {
            let chunk: Vec<RawDiskEntry> = iter.by_ref().take(chunk_size).collect();
            if chunk.is_empty() {
                break;
            }
            chunks.push(chunk);
        }

        let mut built_chunks: Vec<Vec<IndexedEntry>> = Vec::with_capacity(chunks.len());
        thread::scope(|scope| {
            let mut handles = Vec::with_capacity(chunks.len());
            for chunk in chunks {
                handles.push(scope.spawn(move || {
                    let mut out = Vec::with_capacity(chunk.len());
                    for e in chunk {
                        out.push(IndexedEntry::from_raw(
                            e.name,
                            e.path,
                            e.is_dir,
                            e.ext,
                            e.size,
                            e.modified_ms,
                        ));
                    }
                    out
                }));
            }
            for h in handles {
                if let Ok(part) = h.join() {
                    built_chunks.push(part);
                }
            }
        });

        let mut merged = Vec::with_capacity(total);
        for mut part in built_chunks {
            merged.append(&mut part);
        }
        merged
    };

    Some(PersistedIndex {
        last_full_build_ms,
        last_build_ms,
        last_build_mode,
        last_duration_ms,
        last_added,
        last_updated,
        last_removed,
        roots,
        dir_mtimes,
        entries,
    })
}

struct FileSearchEngine {
    entries: RwLock<Arc<Vec<IndexedEntry>>>,
    dir_mtimes: RwLock<HashMap<String, u64>>,
    roots: RwLock<Vec<String>>,
    configured_roots: RwLock<Option<Vec<String>>>,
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
            entries: RwLock::new(Arc::new(Vec::new())),
            dir_mtimes: RwLock::new(HashMap::new()),
            roots: RwLock::new(Vec::new()),
            configured_roots: RwLock::new(None),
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
            thread::spawn(move || {
                eng_sched.run_daily_scheduler();
            });
        }

        // Load persisted index or trigger first-time full build on a background thread
        let eng_init = Arc::clone(self);
        thread::spawn(move || {
            eng_init.background_initialize(custom_roots);
        });
    }

    fn background_initialize(self: &Arc<Self>, custom_roots: Option<Vec<String>>) {
        if self.stopping.load(Ordering::SeqCst) {
            return;
        }
        // If already loaded in memory from an earlier activation in the same process
        if self.has_full_index.load(Ordering::SeqCst) {
            self.maybe_trigger_daily_incremental(custom_roots);
            return;
        }

        let cache_path = self.cache_file_path();
        if let Some(loaded) = load_index_from_disk(&cache_path, &self.stopping) {
            if self.stopping.load(Ordering::SeqCst) {
                return;
            }
            let has_valid_data = !loaded.entries.is_empty() || loaded.last_full_build_ms > 0;
            if has_valid_data {
                let count = loaded.entries.len();
                let loaded_roots = loaded.roots.clone();
                if let Ok(mut entries) = self.entries.write() {
                    *entries = Arc::new(loaded.entries);
                }
                if let Ok(mut mtimes) = self.dir_mtimes.write() {
                    *mtimes = loaded.dir_mtimes;
                }
                if let Ok(mut roots) = self.roots.write() {
                    *roots = loaded.roots;
                }
                if let Ok(mut dur) = self.last_duration_ms.write() {
                    *dur = loaded.last_duration_ms;
                }
                self.indexed_count.store(count, Ordering::SeqCst);
                self.last_full_build_at
                    .store(loaded.last_full_build_ms, Ordering::SeqCst);
                self.last_build_at
                    .store(loaded.last_build_ms, Ordering::SeqCst);
                self.last_build_mode
                    .store(loaded.last_build_mode, Ordering::SeqCst);
                self.added_count.store(loaded.last_added, Ordering::SeqCst);
                self.updated_count
                    .store(loaded.last_updated, Ordering::SeqCst);
                self.removed_count
                    .store(loaded.last_removed, Ordering::SeqCst);
                self.has_full_index.store(true, Ordering::SeqCst);
                self.ready.store(true, Ordering::SeqCst);
                self.recompute_next_schedule();

                let desired_roots: Vec<String> = resolve_scan_roots(custom_roots.clone())
                    .iter()
                    .map(|p| p.to_string_lossy().into_owned())
                    .collect();
                let roots_changed = loaded_roots != desired_roots;
                let now = now_epoch_ms();
                let daily_due = self.daily_auto_enabled.load(Ordering::Relaxed)
                    && now.saturating_sub(loaded.last_build_ms) >= DAILY_INTERVAL_MS;

                if (roots_changed || daily_due) && !self.stopping.load(Ordering::SeqCst) {
                    let _ = self.start_incremental_index(custom_roots, false);
                }
                return;
            }
        }

        if self.stopping.load(Ordering::SeqCst) {
            return;
        }
        // First run ever (no persisted index cache): perform the one-time initial full index build in background
        let _ = self.start_full_index(custom_roots, false);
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
            let custom_roots = self
                .configured_roots
                .read()
                .ok()
                .and_then(|g| g.clone());
            self.maybe_trigger_daily_incremental(custom_roots);
        }
    }

    fn start_incremental_index(
        self: &Arc<Self>,
        explicit_roots: Option<Vec<String>>,
        force: bool,
    ) -> IndexStatusDto {
        // First time ever: if full index has never been built yet, build it once
        if !self.has_full_index.load(Ordering::SeqCst) {
            return self.start_full_index(explicit_roots, force);
        }
        if !force && self.indexing.load(Ordering::SeqCst) {
            return self.status();
        }

        let effective_custom = explicit_roots
            .or_else(|| self.configured_roots.read().ok().and_then(|g| g.clone()));
        let roots = resolve_scan_roots(effective_custom);
        let root_strings: Vec<String> = roots
            .iter()
            .map(|p| p.to_string_lossy().into_owned())
            .collect();

        let my_gen = self.generation.fetch_add(1, Ordering::SeqCst) + 1;
        if let Ok(mut guard) = self.roots.write() {
            *guard = root_strings;
        }
        if let Ok(mut err) = self.last_error.write() {
            *err = None;
        }

        // Keep existing entries live & searchable during background incremental build!
        self.scanned_count.store(0, Ordering::SeqCst);
        self.scanned_dirs.store(0, Ordering::SeqCst);
        self.reused_dirs.store(0, Ordering::SeqCst);
        self.changed_dirs.store(0, Ordering::SeqCst);
        self.added_count.store(0, Ordering::SeqCst);
        self.updated_count.store(0, Ordering::SeqCst);
        self.removed_count.store(0, Ordering::SeqCst);
        self.build_mode.store(MODE_INCREMENTAL, Ordering::SeqCst);
        self.indexing.store(true, Ordering::SeqCst);

        let engine = Arc::clone(self);
        thread::spawn(move || {
            engine.run_incremental_scan(roots, my_gen);
        });

        self.status()
    }

    fn start_full_index(
        self: &Arc<Self>,
        explicit_roots: Option<Vec<String>>,
        force: bool,
    ) -> IndexStatusDto {
        if !force
            && (self.indexing.load(Ordering::SeqCst)
                || (self.ready.load(Ordering::SeqCst)
                    && self.has_full_index.load(Ordering::SeqCst)
                    && self.indexed_count.load(Ordering::SeqCst) > 0))
        {
            return self.status();
        }

        let effective_custom = explicit_roots
            .or_else(|| self.configured_roots.read().ok().and_then(|g| g.clone()));
        let roots = resolve_scan_roots(effective_custom);
        let root_strings: Vec<String> = roots
            .iter()
            .map(|p| p.to_string_lossy().into_owned())
            .collect();

        let my_gen = self.generation.fetch_add(1, Ordering::SeqCst) + 1;
        if let Ok(mut guard) = self.roots.write() {
            *guard = root_strings;
        }
        if let Ok(mut err) = self.last_error.write() {
            *err = None;
        }

        let has_existing_live_index = self.indexed_count.load(Ordering::SeqCst) > 0;
        self.scanned_count.store(0, Ordering::SeqCst);
        self.scanned_dirs.store(0, Ordering::SeqCst);
        self.reused_dirs.store(0, Ordering::SeqCst);
        self.changed_dirs.store(0, Ordering::SeqCst);
        self.added_count.store(0, Ordering::SeqCst);
        self.updated_count.store(0, Ordering::SeqCst);
        self.removed_count.store(0, Ordering::SeqCst);
        if !has_existing_live_index {
            if let Ok(mut entries) = self.entries.write() {
                *entries = Arc::new(Vec::new());
            }
            if let Ok(mut mtimes) = self.dir_mtimes.write() {
                mtimes.clear();
            }
            self.indexed_count.store(0, Ordering::SeqCst);
            self.ready.store(false, Ordering::SeqCst);
        }
        self.build_mode.store(MODE_FULL, Ordering::SeqCst);
        self.indexing.store(true, Ordering::SeqCst);

        let engine = Arc::clone(self);
        thread::spawn(move || {
            engine.run_full_scan(roots, my_gen, !has_existing_live_index);
        });

        self.status()
    }

    fn run_full_scan(
        self: &Arc<Self>,
        roots: Vec<PathBuf>,
        my_gen: u64,
        stream_live_snapshots: bool,
    ) {
        let started = Instant::now();

        let queue_state = Arc::new((
            Mutex::new((VecDeque::<(PathBuf, usize)>::new(), 0usize)),
            Condvar::new(),
        ));
        let staged_entries: Arc<Mutex<Vec<IndexedEntry>>> = Arc::new(Mutex::new(Vec::new()));
        let staged_dir_mtimes: Arc<Mutex<HashMap<String, u64>>> =
            Arc::new(Mutex::new(HashMap::new()));
        let last_live_publish = Arc::new(Mutex::new((0usize, Instant::now())));

        if let Ok(mut guard) = queue_state.0.lock() {
            for root in &roots {
                guard.0.push_back((root.clone(), 0));
            }
        }

        let worker_count = thread::available_parallelism()
            .map(|n| n.get().clamp(2, 6))
            .unwrap_or(4);

        let mut handles = Vec::with_capacity(worker_count);
        for _ in 0..worker_count {
            let engine = Arc::clone(self);
            let q = Arc::clone(&queue_state);
            let staged_e = Arc::clone(&staged_entries);
            let staged_m = Arc::clone(&staged_dir_mtimes);
            let live_pub = Arc::clone(&last_live_publish);
            handles.push(thread::spawn(move || {
                full_worker_loop(
                    engine,
                    q,
                    staged_e,
                    staged_m,
                    live_pub,
                    my_gen,
                    stream_live_snapshots,
                );
            }));
        }

        for h in handles {
            let _ = h.join();
        }

        if self.generation.load(Ordering::SeqCst) != my_gen || self.stopping.load(Ordering::SeqCst)
        {
            return;
        }

        let final_dir_mtimes = staged_dir_mtimes
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();

        let final_entries = staged_entries
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();
        let total_count = final_entries.len();

        let arc_entries = Arc::new(final_entries);
        if let Ok(mut entries) = self.entries.write() {
            *entries = Arc::clone(&arc_entries);
        }
        if let Ok(mut mtimes) = self.dir_mtimes.write() {
            *mtimes = final_dir_mtimes;
        }

        let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
        let finished_at = now_epoch_ms();
        if let Ok(mut dur) = self.last_duration_ms.write() {
            *dur = elapsed_ms;
        }
        self.indexed_count.store(total_count, Ordering::SeqCst);
        self.scanned_count.store(total_count, Ordering::SeqCst);
        self.added_count.store(total_count, Ordering::SeqCst);
        self.updated_count.store(0, Ordering::SeqCst);
        self.removed_count.store(0, Ordering::SeqCst);
        self.last_full_build_at.store(finished_at, Ordering::SeqCst);
        self.last_build_at.store(finished_at, Ordering::SeqCst);
        self.last_build_mode.store(MODE_FULL, Ordering::SeqCst);
        self.has_full_index.store(true, Ordering::SeqCst);
        self.recompute_next_schedule();
        self.ready.store(true, Ordering::SeqCst);
        self.indexing.store(false, Ordering::SeqCst);
        self.build_mode.store(MODE_IDLE, Ordering::SeqCst);

        self.persist_current_index();
    }

    fn run_incremental_scan(self: &Arc<Self>, roots: Vec<PathBuf>, my_gen: u64) {
        let started = Instant::now();

        // Snapshot current Arc in ~20ns (never blocks searches!)
        let old_entries = match self.entries.read() {
            Ok(g) => Arc::clone(&*g),
            Err(_) => Arc::new(Vec::new()),
        };

        // Group entry indices by parent directory without cloning IndexedEntry structs
        let mut existing_indices_by_dir: HashMap<String, Vec<usize>> = HashMap::new();
        for (idx, item) in old_entries.iter().enumerate() {
            if idx & 0x3FFF == 0
                && (self.generation.load(Ordering::Relaxed) != my_gen
                    || self.stopping.load(Ordering::Relaxed))
            {
                return;
            }
            let parent = parent_dir_slice(&item.path);
            if let Some(list) = existing_indices_by_dir.get_mut(parent) {
                list.push(idx);
            } else {
                existing_indices_by_dir.insert(parent.to_string(), vec![idx]);
            }
        }

        let existing_dir_mtimes: HashMap<String, u64> = self
            .dir_mtimes
            .read()
            .map(|g| g.clone())
            .unwrap_or_default();

        let existing_indices_by_dir = Arc::new(existing_indices_by_dir);
        let existing_dir_mtimes = Arc::new(existing_dir_mtimes);

        let queue_state = Arc::new((
            Mutex::new((VecDeque::<(PathBuf, usize)>::new(), 0usize)),
            Condvar::new(),
        ));
        let new_entries: Arc<Mutex<Vec<IndexedEntry>>> =
            Arc::new(Mutex::new(Vec::with_capacity(old_entries.len())));
        let new_dir_mtimes: Arc<Mutex<HashMap<String, u64>>> = Arc::new(Mutex::new(
            HashMap::with_capacity(existing_dir_mtimes.len()),
        ));

        if let Ok(mut guard) = queue_state.0.lock() {
            for root in &roots {
                guard.0.push_back((root.clone(), 0));
            }
        }

        let worker_count = thread::available_parallelism()
            .map(|n| n.get().clamp(2, 6))
            .unwrap_or(4);

        let mut handles = Vec::with_capacity(worker_count);
        for _ in 0..worker_count {
            let engine = Arc::clone(self);
            let q = Arc::clone(&queue_state);
            let prev_entries = Arc::clone(&old_entries);
            let old_by_dir = Arc::clone(&existing_indices_by_dir);
            let old_mtimes = Arc::clone(&existing_dir_mtimes);
            let out_entries = Arc::clone(&new_entries);
            let out_mtimes = Arc::clone(&new_dir_mtimes);
            handles.push(thread::spawn(move || {
                incremental_worker_loop(
                    engine,
                    q,
                    prev_entries,
                    old_by_dir,
                    old_mtimes,
                    out_entries,
                    out_mtimes,
                    my_gen,
                );
            }));
        }

        for h in handles {
            let _ = h.join();
        }

        if self.generation.load(Ordering::SeqCst) != my_gen || self.stopping.load(Ordering::SeqCst)
        {
            return;
        }

        let final_entries = new_entries
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();
        let final_mtimes = new_dir_mtimes
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();

        let mut deleted_dir_entries = 0usize;
        for (old_dir, old_children) in existing_indices_by_dir.iter() {
            if !final_mtimes.contains_key(old_dir) {
                deleted_dir_entries = deleted_dir_entries.saturating_add(old_children.len());
            }
        }
        if deleted_dir_entries > 0 {
            self.removed_count
                .fetch_add(deleted_dir_entries, Ordering::Relaxed);
        }

        let count = final_entries.len();
        if let Ok(mut entries) = self.entries.write() {
            *entries = Arc::new(final_entries);
        }
        if let Ok(mut mtimes) = self.dir_mtimes.write() {
            *mtimes = final_mtimes;
        }

        let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
        let finished_at = now_epoch_ms();
        if let Ok(mut dur) = self.last_duration_ms.write() {
            *dur = elapsed_ms;
        }
        self.indexed_count.store(count, Ordering::SeqCst);
        self.scanned_count.store(count, Ordering::SeqCst);
        self.last_build_at.store(finished_at, Ordering::SeqCst);
        self.last_build_mode
            .store(MODE_INCREMENTAL, Ordering::SeqCst);
        self.recompute_next_schedule();
        self.ready.store(true, Ordering::SeqCst);
        self.indexing.store(false, Ordering::SeqCst);
        self.build_mode.store(MODE_IDLE, Ordering::SeqCst);

        self.persist_current_index();
    }

    fn persist_current_index(&self) {
        if self.stopping.load(Ordering::Relaxed) {
            return;
        }
        // Zero-copy Arc snapshot (never blocks searches or deep-clones millions of entries!)
        let entries_arc = match self.entries.read() {
            Ok(g) => Arc::clone(&*g),
            Err(_) => return,
        };
        let dir_mtimes = match self.dir_mtimes.read() {
            Ok(g) => g.clone(),
            Err(_) => return,
        };
        let roots = self.roots.read().map(|g| g.clone()).unwrap_or_default();
        let last_duration_ms = self.last_duration_ms.read().map(|g| *g).unwrap_or(0.0);

        let meta = PersistedMeta {
            last_full_build_ms: self.last_full_build_at.load(Ordering::Relaxed),
            last_build_ms: self.last_build_at.load(Ordering::Relaxed),
            last_build_mode: self.last_build_mode.load(Ordering::Relaxed),
            last_duration_ms,
            last_added: self.added_count.load(Ordering::Relaxed),
            last_updated: self.updated_count.load(Ordering::Relaxed),
            last_removed: self.removed_count.load(Ordering::Relaxed),
            roots: &roots,
            dir_mtimes: &dir_mtimes,
            entries: &entries_arc,
        };

        let cache_path = self.cache_file_path();
        if let Err(err) = save_index_to_disk(&cache_path, &meta) {
            if let Ok(mut err_slot) = self.last_error.write() {
                *err_slot = Some(format!("Failed to persist index cache: {err}"));
            }
        }
    }

    fn flush_staged_batch(
        &self,
        staged: &Mutex<Vec<IndexedEntry>>,
        batch: &mut Vec<IndexedEntry>,
        my_gen: u64,
        live_publish: Option<&Mutex<(usize, Instant)>>,
    ) -> bool {
        if batch.is_empty() {
            return true;
        }
        if self.generation.load(Ordering::Relaxed) != my_gen
            || self.stopping.load(Ordering::Relaxed)
        {
            batch.clear();
            return false;
        }
        if let Ok(mut entries) = staged.lock() {
            if entries.len() >= MAX_INDEX_ENTRIES {
                batch.clear();
                return false;
            }
            let remaining = MAX_INDEX_ENTRIES - entries.len();
            if batch.len() > remaining {
                batch.truncate(remaining);
            }
            entries.append(batch);
            let len = entries.len();
            self.scanned_count.store(len, Ordering::Relaxed);

            // During the very first full scan, periodically publish a live searchable
            // snapshot without holding `self.entries.write()` on every small batch.
            if let Some(pub_lock) = live_publish {
                if let Ok(mut state) = pub_lock.try_lock() {
                    let (last_len, last_time) = *state;
                    let delta = len.saturating_sub(last_len);
                    let elapsed = last_time.elapsed();
                    let should_publish = (last_len == 0 && len >= 8_192)
                        || (delta >= 65_536 && elapsed >= Duration::from_millis(1200))
                        || (delta >= 16_384 && elapsed >= Duration::from_millis(2500));
                    if should_publish {
                        let snap = Arc::new(entries.clone());
                        if let Ok(mut live) = self.entries.write() {
                            *live = snap;
                        }
                        self.indexed_count.store(len, Ordering::Relaxed);
                        *state = (len, Instant::now());
                    }
                }
            }

            return len < MAX_INDEX_ENTRIES;
        }
        batch.clear();
        true
    }

    /// Everything-class two-phase parallel search using `std::thread::scope`
    /// with per-worker bounded top-K compaction and sub-millisecond cancellation
    /// whenever a newer keystroke arrives.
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

        // Lock-free snapshot in ~20ns
        let snapshot = match self.entries.read() {
            Ok(g) => Arc::clone(&*g),
            Err(_) => {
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
        };

        let total_entries = snapshot.len();
        if total_entries == 0 {
            return SearchResponseDto {
                query: query.to_string(),
                entries: Vec::new(),
                total_matches: 0,
                indexed_count: 0,
                indexing,
                build_mode,
                duration_ms: started.elapsed().as_secs_f64() * 1000.0,
            };
        }

        let worker_count = if total_entries < 24_000 {
            1
        } else {
            thread::available_parallelism()
                .map(|n| n.get().clamp(2, 8))
                .unwrap_or(4)
        };
        let keep_cap = (max_results * 3).max(96);
        let compact_trigger = keep_cap * 4;

        // Phase 1: Ultra-fast exact / prefix / byte-substring search (no path-fuzzy explosion)
        let (mut scored, mut total_matches, cancelled) = run_parallel_scan(
            &snapshot,
            worker_count,
            keep_cap,
            compact_trigger,
            &self.search_seq,
            my_seq,
            |item| score_entry_fast(item, &parsed),
        );

        // Phase 2: Filename-only fuzzy subsequence fallback ONLY when Phase 1 returned
        // fewer than `max_results` items, query tokens are >= 2 bytes, and search wasn't superseded.
        let can_fuzzy = !cancelled
            && scored.len() < max_results
            && !parsed.tokens.is_empty()
            && parsed
                .tokens
                .iter()
                .all(|t| !t.match_path && t.text.len() >= 2);

        if can_fuzzy {
            let existing_indices: Vec<usize> = scored.iter().map(|&(_, idx)| idx).collect();
            let fuzzy_need = max_results.saturating_sub(scored.len()).max(16);
            let (fuzzy_hits, fuzzy_total, _) = run_parallel_scan(
                &snapshot,
                worker_count,
                fuzzy_need * 2,
                fuzzy_need * 8,
                &self.search_seq,
                my_seq,
                |item| {
                    if score_entry_fast(item, &parsed).is_some() {
                        return None;
                    }
                    score_entry_name_fuzzy(item, &parsed)
                },
            );
            total_matches = total_matches.saturating_add(fuzzy_total);
            for hit in fuzzy_hits {
                if !existing_indices.contains(&hit.1) {
                    scored.push(hit);
                }
            }
        }

        if scored.len() > max_results {
            scored.select_nth_unstable_by(max_results, |a, b| {
                b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1))
            });
            scored.truncate(max_results);
        }
        scored.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

        let entries: Vec<SearchEntryDto> = scored
            .into_iter()
            .map(|(score, idx)| {
                let item = &snapshot[idx];
                SearchEntryDto {
                    name: item.name.clone(),
                    path: item.path.clone(),
                    parent_dir: parent_dir_slice(&item.path).to_string(),
                    is_dir: item.is_dir,
                    ext: item.ext.clone(),
                    size: item.size as f64,
                    modified_ms: item.modified_ms as f64,
                    score,
                }
            })
            .collect();

        SearchResponseDto {
            query: query.to_string(),
            entries,
            total_matches,
            indexed_count: total_entries,
            indexing: self.indexing.load(Ordering::Relaxed),
            build_mode: mode_to_str(self.build_mode.load(Ordering::Relaxed)).to_string(),
            duration_ms: started.elapsed().as_secs_f64() * 1000.0,
        }
    }
}

fn compact_top_k(buf: &mut Vec<(f64, usize)>, keep_cap: usize) {
    if buf.len() > keep_cap {
        buf.select_nth_unstable_by(keep_cap, |a, b| {
            b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1))
        });
        buf.truncate(keep_cap);
    }
}

fn run_parallel_scan<F>(
    entries: &[IndexedEntry],
    worker_count: usize,
    keep_cap: usize,
    compact_trigger: usize,
    search_seq: &AtomicU64,
    my_seq: u64,
    scorer: F,
) -> (Vec<(f64, usize)>, usize, bool)
where
    F: Fn(&IndexedEntry) -> Option<f64> + Sync,
{
    let total = entries.len();
    if worker_count <= 1 || total < 16_384 {
        let mut hits: Vec<(f64, usize)> = Vec::with_capacity(keep_cap.min(256));
        let mut matched = 0usize;
        let mut cancelled = false;
        for (idx, item) in entries.iter().enumerate() {
            if idx & (SEARCH_CANCEL_STRIDE - 1) == 0
                && search_seq.load(Ordering::Relaxed) != my_seq
            {
                cancelled = true;
                break;
            }
            if let Some(score) = scorer(item) {
                matched += 1;
                hits.push((score, idx));
                if hits.len() >= compact_trigger {
                    compact_top_k(&mut hits, keep_cap);
                }
            }
        }
        compact_top_k(&mut hits, keep_cap);
        return (hits, matched, cancelled);
    }

    let chunk_size = total.div_ceil(worker_count);
    let mut merged: Vec<(f64, usize)> = Vec::with_capacity(keep_cap * 2);
    let mut total_matched = 0usize;
    let mut any_cancelled = false;

    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(worker_count);
        for (chunk_idx, slice) in entries.chunks(chunk_size).enumerate() {
            let base_offset = chunk_idx * chunk_size;
            let scorer_ref = &scorer;
            handles.push(scope.spawn(move || {
                let mut local_hits: Vec<(f64, usize)> = Vec::with_capacity(keep_cap.min(256));
                let mut local_matched = 0usize;
                let mut local_cancelled = false;
                for (i, item) in slice.iter().enumerate() {
                    if i & (SEARCH_CANCEL_STRIDE - 1) == 0
                        && search_seq.load(Ordering::Relaxed) != my_seq
                    {
                        local_cancelled = true;
                        break;
                    }
                    if let Some(score) = scorer_ref(item) {
                        local_matched += 1;
                        local_hits.push((score, base_offset + i));
                        if local_hits.len() >= compact_trigger {
                            compact_top_k(&mut local_hits, keep_cap);
                        }
                    }
                }
                compact_top_k(&mut local_hits, keep_cap);
                (local_hits, local_matched, local_cancelled)
            }));
        }

        for h in handles {
            if let Ok((mut local_hits, local_matched, local_cancelled)) = h.join() {
                total_matched = total_matched.saturating_add(local_matched);
                any_cancelled |= local_cancelled;
                merged.append(&mut local_hits);
            }
        }
    });

    (merged, total_matched, any_cancelled)
}

fn scan_directory_entries(
    dir: &Path,
    depth: usize,
    engine: &FileSearchEngine,
    my_gen: u64,
    local_subdirs: &mut Vec<(PathBuf, usize)>,
) -> Vec<IndexedEntry> {
    let mut children = Vec::new();
    let Ok(read_dir) = fs::read_dir(dir) else {
        return children;
    };

    for entry_res in read_dir {
        if engine.generation.load(Ordering::Relaxed) != my_gen
            || engine.stopping.load(Ordering::Relaxed)
        {
            break;
        }
        let Ok(entry) = entry_res else {
            continue;
        };
        let Ok(file_type) = entry.file_type() else {
            continue;
        };
        if file_type.is_symlink() {
            continue;
        }

        let path = entry.path();
        if should_skip_virtual_mount(&path) {
            continue;
        }

        let is_dir = file_type.is_dir();
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.is_empty() {
            continue;
        }
        let path_str = path.to_string_lossy().into_owned();
        let ext = if is_dir {
            String::new()
        } else {
            path.extension()
                .map(|e| to_lowercase_fast(&e.to_string_lossy()))
                .unwrap_or_default()
        };

        let (size, modified_ms) = match entry.metadata() {
            Ok(meta) => {
                let sz = if is_dir { 0 } else { meta.len() };
                let mtime = meta
                    .modified()
                    .ok()
                    .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                    .map(|d| d.as_millis() as u64)
                    .unwrap_or(0);
                (sz, mtime)
            }
            Err(_) => (0, 0),
        };

        children.push(IndexedEntry::from_raw(
            name,
            path_str,
            is_dir,
            ext,
            size,
            modified_ms,
        ));

        if is_dir && depth < MAX_SCAN_DEPTH {
            local_subdirs.push((path, depth + 1));
        }
    }

    children
}

fn full_worker_loop(
    engine: Arc<FileSearchEngine>,
    queue_state: Arc<(Mutex<(VecDeque<(PathBuf, usize)>, usize)>, Condvar)>,
    staged_entries: Arc<Mutex<Vec<IndexedEntry>>>,
    staged_dir_mtimes: Arc<Mutex<HashMap<String, u64>>>,
    live_publish: Arc<Mutex<(usize, Instant)>>,
    my_gen: u64,
    stream_live_snapshots: bool,
) {
    let mut local_batch: Vec<IndexedEntry> = Vec::with_capacity(FLUSH_BATCH_SIZE);
    let mut local_mtimes: Vec<(String, u64)> = Vec::with_capacity(256);
    let mut local_subdirs: Vec<(PathBuf, usize)> = Vec::with_capacity(128);
    let pub_opt = if stream_live_snapshots {
        Some(live_publish.as_ref())
    } else {
        None
    };

    loop {
        if engine.generation.load(Ordering::Relaxed) != my_gen
            || engine.stopping.load(Ordering::Relaxed)
            || engine.scanned_count.load(Ordering::Relaxed) >= MAX_INDEX_ENTRIES
        {
            break;
        }

        let next_item = {
            let mut guard = match queue_state.0.lock() {
                Ok(g) => g,
                Err(_) => break,
            };
            loop {
                if engine.generation.load(Ordering::Relaxed) != my_gen
                    || engine.stopping.load(Ordering::Relaxed)
                    || engine.scanned_count.load(Ordering::Relaxed) >= MAX_INDEX_ENTRIES
                {
                    return;
                }
                if let Some(item) = guard.0.pop_front() {
                    guard.1 += 1;
                    break Some(item);
                }
                if guard.1 == 0 {
                    queue_state.1.notify_all();
                    break None;
                }
                guard = match queue_state
                    .1
                    .wait_timeout(guard, Duration::from_millis(120))
                {
                    Ok((g, _)) => g,
                    Err(_) => break None,
                };
            }
        };

        let Some((dir, depth)) = next_item else {
            break;
        };

        local_subdirs.clear();
        let parent_str = dir.to_string_lossy().into_owned();
        let mtime = dir_mtime_ms(&dir);
        local_mtimes.push((parent_str, mtime));
        engine.scanned_dirs.fetch_add(1, Ordering::Relaxed);
        engine.changed_dirs.fetch_add(1, Ordering::Relaxed);

        let mut children = scan_directory_entries(&dir, depth, &engine, my_gen, &mut local_subdirs);
        local_batch.append(&mut children);

        if local_batch.len() >= FLUSH_BATCH_SIZE {
            let keep_going =
                engine.flush_staged_batch(&staged_entries, &mut local_batch, my_gen, pub_opt);
            if !keep_going {
                local_subdirs.clear();
            }
        }

        if local_mtimes.len() >= 256 {
            if let Ok(mut map) = staged_dir_mtimes.lock() {
                for (k, v) in local_mtimes.drain(..) {
                    map.insert(k, v);
                }
            }
        }

        if let Ok(mut guard) = queue_state.0.lock() {
            if engine.scanned_count.load(Ordering::Relaxed) < MAX_INDEX_ENTRIES
                && engine.generation.load(Ordering::Relaxed) == my_gen
                && !engine.stopping.load(Ordering::Relaxed)
            {
                for sub in local_subdirs.drain(..) {
                    guard.0.push_back(sub);
                }
            }
            guard.1 = guard.1.saturating_sub(1);
            queue_state.1.notify_all();
        }
    }

    let _ = engine.flush_staged_batch(&staged_entries, &mut local_batch, my_gen, pub_opt);
    if !local_mtimes.is_empty() {
        if let Ok(mut map) = staged_dir_mtimes.lock() {
            for (k, v) in local_mtimes.drain(..) {
                map.insert(k, v);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn incremental_worker_loop(
    engine: Arc<FileSearchEngine>,
    queue_state: Arc<(Mutex<(VecDeque<(PathBuf, usize)>, usize)>, Condvar)>,
    prev_entries: Arc<Vec<IndexedEntry>>,
    existing_by_dir: Arc<HashMap<String, Vec<usize>>>,
    existing_dir_mtimes: Arc<HashMap<String, u64>>,
    new_entries: Arc<Mutex<Vec<IndexedEntry>>>,
    new_dir_mtimes: Arc<Mutex<HashMap<String, u64>>>,
    my_gen: u64,
) {
    let mut local_batch: Vec<IndexedEntry> = Vec::with_capacity(FLUSH_BATCH_SIZE);
    let mut local_mtimes: Vec<(String, u64)> = Vec::with_capacity(256);
    let mut local_subdirs: Vec<(PathBuf, usize)> = Vec::with_capacity(128);

    loop {
        if engine.generation.load(Ordering::Relaxed) != my_gen
            || engine.stopping.load(Ordering::Relaxed)
            || engine.scanned_count.load(Ordering::Relaxed) >= MAX_INDEX_ENTRIES
        {
            break;
        }

        let next_item = {
            let mut guard = match queue_state.0.lock() {
                Ok(g) => g,
                Err(_) => break,
            };
            loop {
                if engine.generation.load(Ordering::Relaxed) != my_gen
                    || engine.stopping.load(Ordering::Relaxed)
                    || engine.scanned_count.load(Ordering::Relaxed) >= MAX_INDEX_ENTRIES
                {
                    return;
                }
                if let Some(item) = guard.0.pop_front() {
                    guard.1 += 1;
                    break Some(item);
                }
                if guard.1 == 0 {
                    queue_state.1.notify_all();
                    break None;
                }
                guard = match queue_state
                    .1
                    .wait_timeout(guard, Duration::from_millis(120))
                {
                    Ok((g, _)) => g,
                    Err(_) => break None,
                };
            }
        };

        let Some((dir, depth)) = next_item else {
            break;
        };

        local_subdirs.clear();
        let dir_str = dir.to_string_lossy().into_owned();
        let cur_mtime = dir_mtime_ms(&dir);
        engine.scanned_dirs.fetch_add(1, Ordering::Relaxed);

        let unchanged = cur_mtime != 0
            && existing_dir_mtimes
                .get(&dir_str)
                .map(|&prev| prev == cur_mtime)
                .unwrap_or(false)
            && existing_by_dir.contains_key(&dir_str);

        if unchanged {
            engine.reused_dirs.fetch_add(1, Ordering::Relaxed);
            local_mtimes.push((dir_str.clone(), cur_mtime));
            if let Some(cached_indices) = existing_by_dir.get(&dir_str) {
                for &idx in cached_indices {
                    let item = &prev_entries[idx];
                    if item.is_dir && depth < MAX_SCAN_DEPTH {
                        let child_path = PathBuf::from(&item.path);
                        if !should_skip_virtual_mount(&child_path) {
                            local_subdirs.push((child_path, depth + 1));
                        }
                    }
                    local_batch.push(item.clone());
                }
            }
        } else {
            engine.changed_dirs.fetch_add(1, Ordering::Relaxed);
            local_mtimes.push((dir_str.clone(), cur_mtime));
            let fresh = scan_directory_entries(&dir, depth, &engine, my_gen, &mut local_subdirs);

            if let Some(old_indices) = existing_by_dir.get(&dir_str) {
                let old_map: HashMap<&str, (bool, u64, u64)> = old_indices
                    .iter()
                    .map(|&i| {
                        let e = &prev_entries[i];
                        (e.path.as_str(), (e.is_dir, e.size, e.modified_ms))
                    })
                    .collect();
                let mut seen_old = 0usize;
                let mut added = 0usize;
                let mut updated = 0usize;
                for item in &fresh {
                    match old_map.get(item.path.as_str()) {
                        None => added += 1,
                        Some(&(old_dir, old_size, old_mtime)) => {
                            seen_old += 1;
                            if old_dir != item.is_dir
                                || old_size != item.size
                                || old_mtime != item.modified_ms
                            {
                                updated += 1;
                            }
                        }
                    }
                }
                let removed = old_map.len().saturating_sub(seen_old);
                if added > 0 {
                    engine.added_count.fetch_add(added, Ordering::Relaxed);
                }
                if updated > 0 {
                    engine.updated_count.fetch_add(updated, Ordering::Relaxed);
                }
                if removed > 0 {
                    engine.removed_count.fetch_add(removed, Ordering::Relaxed);
                }
            } else if !fresh.is_empty() {
                engine.added_count.fetch_add(fresh.len(), Ordering::Relaxed);
            }

            local_batch.extend(fresh);
        }

        if local_batch.len() >= FLUSH_BATCH_SIZE
            && !engine.flush_staged_batch(&new_entries, &mut local_batch, my_gen, None)
        {
            local_subdirs.clear();
        }

        if local_mtimes.len() >= 256 {
            if let Ok(mut map) = new_dir_mtimes.lock() {
                for (k, v) in local_mtimes.drain(..) {
                    map.insert(k, v);
                }
            }
        }

        if let Ok(mut guard) = queue_state.0.lock() {
            if engine.scanned_count.load(Ordering::Relaxed) < MAX_INDEX_ENTRIES
                && engine.generation.load(Ordering::Relaxed) == my_gen
                && !engine.stopping.load(Ordering::Relaxed)
            {
                for sub in local_subdirs.drain(..) {
                    guard.0.push_back(sub);
                }
            }
            guard.1 = guard.1.saturating_sub(1);
            queue_state.1.notify_all();
        }
    }

    let _ = engine.flush_staged_batch(&new_entries, &mut local_batch, my_gen, None);
    if !local_mtimes.is_empty() {
        if let Ok(mut map) = new_dir_mtimes.lock() {
            for (k, v) in local_mtimes.drain(..) {
                map.insert(k, v);
            }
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
fn should_skip_virtual_mount(_path: &Path) -> bool {
    false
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
    if !query.exts.is_empty() && (entry.is_dir || !query.exts.iter().any(|e| e == &entry.ext)) {
        return false;
    }
    true
}

/// Phase 1 fast scorer: exact, prefix, and byte-substring matching with ZERO heap allocations.
#[inline]
fn score_entry_fast(entry: &IndexedEntry, query: &ParsedQuery) -> Option<f64> {
    if !passes_filters(entry, query) {
        return None;
    }
    if query.tokens.is_empty() {
        return Some(if entry.is_dir { 55.0 } else { 50.0 });
    }

    let name_bytes = entry.name_lower.as_bytes();
    let path_bytes = entry.path_lower.as_bytes();
    let mut total_score = 0.0;

    for token in &query.tokens {
        let needle = token.text.as_bytes();
        let token_score = if token.match_path {
            let pos = find_bytes(path_bytes, needle)?;
            115.0 - (pos as f64).min(40.0) * 0.3
        } else if name_bytes == needle {
            240.0
        } else if name_bytes.starts_with(needle) {
            180.0
        } else if let Some(pos) = find_bytes(name_bytes, needle) {
            let boundary = pos == 0
                || matches!(
                    name_bytes[pos - 1],
                    b'_' | b'-' | b' ' | b'.' | b'(' | b'['
                );
            (if boundary { 145.0 } else { 120.0 }) - (pos as f64).min(30.0) * 0.5
        } else if needle.len() >= 2 {
            // Only fall back to path substring when token has >= 2 bytes (avoids matching
            // every file under `C:/Users/...` on single-letter queries like `u` or `c`).
            let pos = find_bytes(path_bytes, needle)?;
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
    if !passes_filters(entry, query) {
        return None;
    }
    let mut total_score = 0.0;
    for token in &query.tokens {
        let fuzzy = fuzzy_subsequence_score(&entry.name_lower, &token.text)?;
        total_score += 75.0 + fuzzy;
    }
    let length_bonus = 24.0 / (entry.name.len() as f64 + 8.0);
    let depth_penalty = (entry.depth as f64) * 0.35;
    Some(total_score + length_bonus - depth_penalty)
}

fn fuzzy_subsequence_score(haystack: &str, needle: &str) -> Option<f64> {
    if haystack.len() < needle.len() {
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
    let custom_roots = parse_custom_roots_setting(
        obox.workspace.get_configuration("fileSearch.customRoots"),
    );
    let daily_auto = parse_bool_setting(
        obox.workspace
            .get_configuration("fileSearch.dailyAutoIncremental"),
        true,
    );
    eng.bootstrap(&context.global_storage_path, custom_roots, daily_auto);

    {
        let eng_search = Arc::clone(&eng);
        let d = obox.commands.register_command("fileSearch.search", move |args| {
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
        let d = obox.commands.register_command("fileSearch.getStatus", move |_args| {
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
        let d = obox.commands.register_command("fileSearch.openPath", move |args| {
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
        let d = obox.commands.register_command("fileSearch.revealPath", move |args| {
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
        let d = obox.commands.register_command("fileSearch.openApp", move |_args| {
            apps_api.open("file-search", None);
            Ok(json!({ "ok": true }))
        });
        context.subscriptions.push(d);
    }

    let provider_disp = obox.search.register_search_provider(&SearchProviderRegistration {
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
        "providerId": "file-search.provider",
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
