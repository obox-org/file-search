use obox_ext_sdk::{
    ExtensionContext, OboxApi, OboxHostVTable, SearchProviderRegistration, OBOX_EXT_ABI_VERSION,
};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::VecDeque;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock, RwLock};
use std::thread;
use std::time::{Instant, UNIX_EPOCH};

const MAX_INDEX_ENTRIES: usize = 10_000_000;
const MAX_SCAN_DEPTH: usize = 64;
const FLUSH_BATCH_SIZE: usize = 4_096;

#[derive(Clone)]
struct IndexedEntry {
    name: String,
    name_lower: String,
    path: String,
    path_lower: String,
    parent_dir: String,
    is_dir: bool,
    ext: String,
    size: u64,
    modified_ms: u64,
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
    duration_ms: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct IndexStatusDto {
    ready: bool,
    indexing: bool,
    indexed_count: usize,
    roots: Vec<String>,
    last_duration_ms: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

struct FileSearchEngine {
    entries: RwLock<Vec<IndexedEntry>>,
    roots: RwLock<Vec<String>>,
    ready: AtomicBool,
    indexing: AtomicBool,
    indexed_count: AtomicUsize,
    last_duration_ms: RwLock<f64>,
    last_error: RwLock<Option<String>>,
    generation: AtomicU64,
}

impl FileSearchEngine {
    fn new() -> Self {
        Self {
            entries: RwLock::new(Vec::new()),
            roots: RwLock::new(Vec::new()),
            ready: AtomicBool::new(false),
            indexing: AtomicBool::new(false),
            indexed_count: AtomicUsize::new(0),
            last_duration_ms: RwLock::new(0.0),
            last_error: RwLock::new(None),
            generation: AtomicU64::new(0),
        }
    }

    fn status(&self) -> IndexStatusDto {
        let roots = self.roots.read().map(|g| g.clone()).unwrap_or_default();
        let last_duration_ms = self.last_duration_ms.read().map(|g| *g).unwrap_or(0.0);
        let error = self.last_error.read().ok().and_then(|g| g.clone());
        IndexStatusDto {
            ready: self.ready.load(Ordering::Relaxed),
            indexing: self.indexing.load(Ordering::Relaxed),
            indexed_count: self.indexed_count.load(Ordering::Relaxed),
            roots,
            last_duration_ms,
            error,
        }
    }

    fn stop(&self) {
        self.generation.fetch_add(1, Ordering::SeqCst);
        self.indexing.store(false, Ordering::SeqCst);
    }

    fn start_index(self: &Arc<Self>, custom_roots: Option<Vec<String>>, force: bool) -> IndexStatusDto {
        if !force
            && (self.indexing.load(Ordering::SeqCst)
                || (self.ready.load(Ordering::SeqCst)
                    && self.indexed_count.load(Ordering::SeqCst) > 0))
        {
            return self.status();
        }

        let roots = resolve_scan_roots(custom_roots);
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
        if let Ok(mut entries) = self.entries.write() {
            entries.clear();
        }
        self.indexed_count.store(0, Ordering::SeqCst);
        self.ready.store(false, Ordering::SeqCst);
        self.indexing.store(true, Ordering::SeqCst);

        let engine = Arc::clone(self);
        thread::spawn(move || {
            engine.run_parallel_scan(roots, my_gen);
        });

        self.status()
    }

    fn run_parallel_scan(self: &Arc<Self>, roots: Vec<PathBuf>, my_gen: u64) {
        let started = Instant::now();

        let queue_state = Arc::new((
            Mutex::new((VecDeque::<(PathBuf, usize)>::new(), 0usize)),
            Condvar::new(),
        ));

        {
            if let Ok(mut guard) = queue_state.0.lock() {
                for root in &roots {
                    guard.0.push_back((root.clone(), 0));
                }
            }
        }

        let worker_count = thread::available_parallelism()
            .map(|n| n.get().clamp(2, 6))
            .unwrap_or(4);

        let mut handles = Vec::with_capacity(worker_count);
        for _ in 0..worker_count {
            let engine = Arc::clone(self);
            let q = Arc::clone(&queue_state);
            handles.push(thread::spawn(move || {
                worker_loop(engine, q, my_gen);
            }));
        }

        for h in handles {
            let _ = h.join();
        }

        if self.generation.load(Ordering::SeqCst) != my_gen {
            return;
        }

        let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
        if let Ok(mut dur) = self.last_duration_ms.write() {
            *dur = elapsed_ms;
        }
        if let Ok(entries) = self.entries.read() {
            self.indexed_count.store(entries.len(), Ordering::SeqCst);
        }
        self.ready.store(true, Ordering::SeqCst);
        self.indexing.store(false, Ordering::SeqCst);
    }

    fn flush_batch(&self, batch: &mut Vec<IndexedEntry>, my_gen: u64) -> bool {
        if batch.is_empty() {
            return true;
        }
        if self.generation.load(Ordering::Relaxed) != my_gen {
            batch.clear();
            return false;
        }
        if let Ok(mut entries) = self.entries.write() {
            if entries.len() >= MAX_INDEX_ENTRIES {
                batch.clear();
                return false;
            }
            let remaining = MAX_INDEX_ENTRIES - entries.len();
            if batch.len() > remaining {
                batch.truncate(remaining);
            }
            entries.append(batch);
            self.indexed_count.store(entries.len(), Ordering::Relaxed);
            return entries.len() < MAX_INDEX_ENTRIES;
        }
        batch.clear();
        true
    }

    fn search(&self, query: &str, limit: usize) -> SearchResponseDto {
        let started = Instant::now();
        let trimmed = query.trim();
        let indexed_count = self.indexed_count.load(Ordering::Relaxed);
        let indexing = self.indexing.load(Ordering::Relaxed);

        if trimmed.is_empty() {
            return SearchResponseDto {
                query: query.to_string(),
                entries: Vec::new(),
                total_matches: 0,
                indexed_count,
                indexing,
                duration_ms: started.elapsed().as_secs_f64() * 1000.0,
            };
        }

        let parsed = parse_query(trimmed);
        let max_results = limit.clamp(1, 500);

        let guard = match self.entries.read() {
            Ok(g) => g,
            Err(_) => {
                return SearchResponseDto {
                    query: query.to_string(),
                    entries: Vec::new(),
                    total_matches: 0,
                    indexed_count,
                    indexing,
                    duration_ms: started.elapsed().as_secs_f64() * 1000.0,
                };
            }
        };

        let mut scored: Vec<(f64, usize)> = guard
            .par_iter()
            .enumerate()
            .filter_map(|(idx, item)| score_entry(item, &parsed).map(|s| (s, idx)))
            .collect();

        let total_matches = scored.len();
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
                let item = &guard[idx];
                SearchEntryDto {
                    name: item.name.clone(),
                    path: item.path.clone(),
                    parent_dir: item.parent_dir.clone(),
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
            indexed_count: guard.len(),
            indexing: self.indexing.load(Ordering::Relaxed),
            duration_ms: started.elapsed().as_secs_f64() * 1000.0,
        }
    }
}

fn worker_loop(
    engine: Arc<FileSearchEngine>,
    queue_state: Arc<(Mutex<(VecDeque<(PathBuf, usize)>, usize)>, Condvar)>,
    my_gen: u64,
) {
    let mut local_batch: Vec<IndexedEntry> = Vec::with_capacity(FLUSH_BATCH_SIZE);
    let mut local_subdirs: Vec<(PathBuf, usize)> = Vec::with_capacity(128);

    loop {
        if engine.generation.load(Ordering::Relaxed) != my_gen
            || engine.indexed_count.load(Ordering::Relaxed) >= MAX_INDEX_ENTRIES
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
                    || engine.indexed_count.load(Ordering::Relaxed) >= MAX_INDEX_ENTRIES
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
                guard = match queue_state.1.wait(guard) {
                    Ok(g) => g,
                    Err(_) => break None,
                };
            }
        };

        let Some((dir, depth)) = next_item else {
            break;
        };

        local_subdirs.clear();
        if let Ok(read_dir) = fs::read_dir(&dir) {
            let parent_str = dir.to_string_lossy().into_owned();
            for entry_res in read_dir {
                if engine.generation.load(Ordering::Relaxed) != my_gen {
                    break;
                }
                let Ok(entry) = entry_res else {
                    continue;
                };
                let Ok(file_type) = entry.file_type() else {
                    continue;
                };

                // Skip symlinks/junctions only (prevents NTFS/POSIX cyclic loops while still scanning ALL real directories)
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
                        .map(|e| e.to_string_lossy().to_lowercase())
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

                local_batch.push(IndexedEntry {
                    name_lower: name.to_lowercase(),
                    path_lower: path_str.to_lowercase(),
                    name,
                    path: path_str,
                    parent_dir: parent_str.clone(),
                    is_dir,
                    ext,
                    size,
                    modified_ms,
                });

                if is_dir && depth < MAX_SCAN_DEPTH {
                    local_subdirs.push((path, depth + 1));
                }

                if local_batch.len() >= FLUSH_BATCH_SIZE && !engine.flush_batch(&mut local_batch, my_gen)
                {
                    local_subdirs.clear();
                    break;
                }
            }
        }

        if let Ok(mut guard) = queue_state.0.lock() {
            if engine.indexed_count.load(Ordering::Relaxed) < MAX_INDEX_ENTRIES
                && engine.generation.load(Ordering::Relaxed) == my_gen
            {
                for sub in local_subdirs.drain(..) {
                    guard.0.push_back(sub);
                }
            }
            guard.1 = guard.1.saturating_sub(1);
            queue_state.1.notify_all();
        }
    }

    let _ = engine.flush_batch(&mut local_batch, my_gen);
}

#[cfg(target_os = "linux")]
fn should_skip_virtual_mount(path: &Path) -> bool {
    // Only skip Linux kernel pseudo-filesystems so every real directory on disk is indexed
    let s = path.to_string_lossy();
    s == "/proc" || s == "/sys" || s == "/dev" || s == "/run"
}

#[cfg(target_os = "macos")]
fn should_skip_virtual_mount(path: &Path) -> bool {
    // Skip /dev and the APFS duplicate firmlink /System/Volumes/Data (already indexed under /)
    let s = path.to_string_lossy();
    s == "/dev" || s == "/System/Volumes/Data"
}

#[cfg(target_os = "windows")]
fn should_skip_virtual_mount(_path: &Path) -> bool {
    // Index ALL real directories across ALL drives without skipping AppData/Windows/node_modules/etc.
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
        let lower = part.to_lowercase();
        if lower == "dir:" || lower == "folder:" {
            only_dirs = true;
            continue;
        }
        if let Some(rest) = lower.strip_prefix("dir:").or_else(|| lower.strip_prefix("folder:")) {
            only_dirs = true;
            if !rest.is_empty() {
                tokens.push(QueryToken {
                    match_path: rest.contains('/') || rest.contains('\\'),
                    text: rest.to_string(),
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
                tokens.push(QueryToken {
                    match_path: rest.contains('/') || rest.contains('\\'),
                    text: rest.to_string(),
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
                    text: rest.to_string(),
                    match_path: true,
                });
            }
            continue;
        }
        let cleaned = lower.replace('*', "");
        if !cleaned.is_empty() {
            tokens.push(QueryToken {
                match_path: cleaned.contains('/') || cleaned.contains('\\'),
                text: cleaned,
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

fn score_entry(entry: &IndexedEntry, query: &ParsedQuery) -> Option<f64> {
    if query.only_dirs && !entry.is_dir {
        return None;
    }
    if query.only_files && entry.is_dir {
        return None;
    }
    if !query.exts.is_empty() {
        if entry.is_dir || !query.exts.iter().any(|e| e == &entry.ext) {
            return None;
        }
    }

    if query.tokens.is_empty() {
        return Some(if entry.is_dir { 55.0 } else { 50.0 });
    }

    let mut total_score = 0.0;
    for token in &query.tokens {
        let token_score = if token.match_path {
            score_path_token(&entry.path_lower, &token.text)?
        } else {
            score_name_or_path(&entry.name_lower, &entry.path_lower, &token.text)?
        };
        total_score += token_score;
    }

    // Prefer shorter names and shallower paths slightly for crisp Everything-style ranking
    let length_bonus = 24.0 / (entry.name.len() as f64 + 8.0);
    let depth_penalty = (entry.path.matches(['\\', '/']).count() as f64) * 0.35;
    Some(total_score + length_bonus - depth_penalty)
}

fn score_name_or_path(name_lower: &str, path_lower: &str, needle: &str) -> Option<f64> {
    if name_lower == needle {
        return Some(240.0);
    }
    if name_lower.starts_with(needle) {
        return Some(180.0);
    }
    if let Some(pos) = name_lower.find(needle) {
        let boundary = pos == 0
            || matches!(
                name_lower.as_bytes()[pos - 1],
                b'_' | b'-' | b' ' | b'.' | b'(' | b'['
            );
        return Some(if boundary { 145.0 } else { 120.0 } - (pos as f64).min(30.0) * 0.5);
    }
    if let Some(fuzzy) = fuzzy_subsequence_score(name_lower, needle) {
        return Some(85.0 + fuzzy);
    }
    if let Some(pos) = path_lower.find(needle) {
        return Some(62.0 - (pos as f64).min(40.0) * 0.25);
    }
    if let Some(fuzzy) = fuzzy_subsequence_score(path_lower, needle) {
        return Some(28.0 + fuzzy * 0.5);
    }
    None
}

fn score_path_token(path_lower: &str, needle: &str) -> Option<f64> {
    let normalized_needle = needle.replace('/', "\\");
    let normalized_path = path_lower.replace('/', "\\");
    if let Some(pos) = normalized_path.find(&normalized_needle) {
        return Some(115.0 - (pos as f64).min(40.0) * 0.3);
    }
    fuzzy_subsequence_score(&normalized_path, &normalized_needle).map(|s| 45.0 + s * 0.5)
}

fn fuzzy_subsequence_score(haystack: &str, needle: &str) -> Option<f64> {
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
    let s = val?.as_str()?.trim().to_string();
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

fn on_activate(context: &mut ExtensionContext, obox: &OboxApi) -> Result<Value, String> {
    let eng = engine();
    let custom_roots = parse_custom_roots_setting(
        obox.workspace.get_configuration("fileSearch.customRoots"),
    );
    eng.start_index(custom_roots, false);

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
        let d = obox.commands.register_command("fileSearch.getStatus", move |_args| {
            let status = eng_status.status();
            serde_json::to_value(status).map_err(|e| e.to_string())
        });
        context.subscriptions.push(d);
    }

    {
        let eng_rebuild = Arc::clone(&eng);
        let d = obox
            .commands
            .register_command("fileSearch.rebuildIndex", move |args| {
                let explicit_roots: Option<Vec<String>> = args.first().and_then(|v| {
                    if let Some(arr) = v.as_array() {
                        let list: Vec<String> = arr
                            .iter()
                            .filter_map(|x| x.as_str().map(|s| s.trim().to_string()))
                            .filter(|s| !s.is_empty())
                            .collect();
                        if list.is_empty() {
                            None
                        } else {
                            Some(list)
                        }
                    } else {
                        parse_custom_roots_setting(Some(v.clone()))
                    }
                });
                let status = eng_rebuild.start_index(explicit_roots, true);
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
        rebuild_command: Some("fileSearch.rebuildIndex".to_string()),
        priority: Some(100),
    });
    context.subscriptions.push(provider_disp);

    context
        .logger
        .info("Rust file-search extension activated; full-disk indexing started.");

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
