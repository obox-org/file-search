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

const INDEX_DIR_NAME: &str = "index";
const INDEX_TABLE_FILENAME: &str = "file-index.idx";
const INDEX_META_FILENAME: &str = "index-table.json";
const LEGACY_CACHE_FILENAME: &str = "file-index-v1.bin";

const INDEX_MAGIC_V1: &[u8; 8] = b"OBOXIDX1";
const INDEX_MAGIC_V2: &[u8; 8] = b"OBOXIDX2";
const INDEX_MAGIC_V3: &[u8; 8] = b"OBOXIDX3";
const INDEX_FORMAT_VERSION_V1: u32 = 1;
const INDEX_FORMAT_VERSION_V2: u32 = 2;
const INDEX_FORMAT_VERSION_V3: u32 = 3;

const INDEX_ALGORITHM_NAME: &str = "DirectoryTree + PrefixTree + Trigram/CJK InvertedIndex";
const MAX_STRING_BYTES: usize = 64 * 1024;
const MAX_U32_ARRAY_LEN: usize = 250_000_000;
const SEARCH_CANCEL_STRIDE: usize = 4_096;
const NON_ASCII_GRAM_TAG: u32 = 0x8000_0000;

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

fn expand_tilde_path(raw: &str) -> Option<PathBuf> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(rest) = trimmed
        .strip_prefix("~/")
        .or_else(|| trimmed.strip_prefix("~\\"))
    {
        if let Some(home) = user_home_dir() {
            return Some(home.join(rest));
        }
    } else if trimmed == "~" {
        if let Some(home) = user_home_dir() {
            return Some(home);
        }
    }
    Some(PathBuf::from(trimmed))
}

fn resolve_legacy_storage_dir(raw: &str) -> PathBuf {
    if let Some(p) = expand_tilde_path(raw) {
        return p;
    }
    if let Some(home) = user_home_dir() {
        return home
            .join("obox")
            .join("storage")
            .join("file-search.community");
    }
    std::env::temp_dir().join("obox-file-search")
}

/// Resolves the index table directory INSIDE the extension directory (`<extension_path>/index`).
/// Falls back to global storage only if `extension_path` is empty or non-writable.
fn resolve_index_dir(extension_path_raw: &str, fallback_storage_raw: &str) -> PathBuf {
    if let Some(ext_dir) = expand_tilde_path(extension_path_raw) {
        if ext_dir.is_dir() || fs::create_dir_all(&ext_dir).is_ok() {
            let idx_dir = ext_dir.join(INDEX_DIR_NAME);
            if fs::create_dir_all(&idx_dir).is_ok() {
                return idx_dir;
            }
        }
    }
    let fallback = resolve_legacy_storage_dir(fallback_storage_raw).join(INDEX_DIR_NAME);
    let _ = fs::create_dir_all(&fallback);
    fallback
}

/// Fast lowercase helper avoiding UTF-8 char decoding on pure-ASCII names/paths.
#[inline]
fn to_lowercase_fast(s: &str) -> String {
    if s.is_ascii() {
        s.to_ascii_lowercase()
    } else {
        s.to_lowercase()
    }
}

/// Normalizes a directory path to lowercase with `/` separators and computes tree depth.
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

/// Zero-allocation slice helper to obtain the parent directory of a path.
fn parent_dir_slice(path: &str) -> &str {
    let trimmed = path.trim_end_matches(['\\', '/']);
    let Some(pos) = trimmed.rfind(['\\', '/']) else {
        return "";
    };
    if pos == 0 {
        return &path[..1];
    }
    let bytes = trimmed.as_bytes();
    if pos == 2 && bytes[1] == b':' {
        return &path[..=pos];
    }
    &trimmed[..pos]
}

fn join_dir_and_name(dir: &str, name: &str) -> String {
    if dir.is_empty() {
        return name.to_string();
    }
    let mut out = String::with_capacity(dir.len() + 1 + name.len());
    out.push_str(dir);
    if !dir.ends_with('\\') && !dir.ends_with('/') {
        if dir.contains('\\') {
            out.push('\\');
        } else {
            out.push('/');
        }
    }
    out.push_str(name);
    out
}

// ============================================================================
// Core Tree + Inverted Index Data Structures
//
// 1. `DirNode` Tree: stores each directory path once (saves ~65% RAM vs storing
//    full paths per file) + CSR `dir_entry_offsets`/`dir_entry_ids` child map.
// 2. `prefix_tree: Vec<u32>`: lexicographically sorted entry IDs by `name_lower`,
//    enabling O(log N) prefix & exact lookup (< 0.05ms on millions of files).
// 3. `FlatCsrIndex` (`gram_index`, `dir_gram_index`, `ext_index`):
//    Cache-contiguous Compressed Sparse Row inverted index mapping:
//      - ASCII 3-byte trigrams (`0x00_b0_b1_b2`)
//      - Non-ASCII / CJK Unicode character unigrams (`0x8000_0000 | ch`)
//      - Extension IDs
//    Combined with rarest-first galloping intersection (`O(min * log(max))`),
//    substring & CJK queries narrow millions of entries down to a handful of
//    candidates in < 0.5ms.
// ============================================================================

#[derive(Clone)]
struct DirNode {
    path: String,
    path_lower: String,
    parent_id: u32,
    depth: u16,
    mtime_ms: u64,
}

impl DirNode {
    fn new(path: String, parent_id: u32, mtime_ms: u64) -> Self {
        let (path_lower, depth) = normalize_path_lower_and_depth(&path);
        Self {
            path,
            path_lower,
            parent_id,
            depth,
            mtime_ms,
        }
    }
}

#[derive(Clone)]
struct IndexedEntry {
    name: String,
    name_lower: String,
    dir_id: u32,
    ext_id: u16,
    size: u64,
    modified_ms: u64,
    is_dir: bool,
}

#[derive(Clone, Default)]
struct FlatCsrIndex {
    keys: Vec<u32>,
    offsets: Vec<u32>,
    postings: Vec<u32>,
}

impl FlatCsrIndex {
    #[inline]
    fn get(&self, key: u32) -> Option<&[u32]> {
        let pos = self.keys.binary_search(&key).ok()?;
        let start = self.offsets[pos] as usize;
        let end = self.offsets[pos + 1] as usize;
        Some(&self.postings[start..end])
    }

    #[inline]
    fn bucket_count(&self) -> usize {
        self.keys.len()
    }

    #[inline]
    fn posting_count(&self) -> usize {
        self.postings.len()
    }
}

/// Extracts unique indexable grams from a lowercased string into `out`:
/// - All 3-byte contiguous ASCII trigrams: `(b0 << 16) | (b1 << 8) | b2`
/// - All non-ASCII (e.g. CJK / accented) Unicode chars: `0x8000_0000 | (ch as u32)`
fn extract_grams_into(lower: &str, out: &mut Vec<u32>) {
    out.clear();
    let bytes = lower.as_bytes();
    if lower.is_ascii() {
        if bytes.len() >= 3 {
            for w in bytes.windows(3) {
                let g = ((w[0] as u32) << 16) | ((w[1] as u32) << 8) | (w[2] as u32);
                out.push(g);
            }
        }
    } else {
        // Extract non-ASCII character unigrams and ASCII 3-byte runs
        let mut ascii_run_start: Option<usize> = None;
        for (byte_idx, ch) in lower.char_indices() {
            if ch.is_ascii() {
                if ascii_run_start.is_none() {
                    ascii_run_start = Some(byte_idx);
                }
            } else {
                if let Some(start) = ascii_run_start.take() {
                    let run = &bytes[start..byte_idx];
                    if run.len() >= 3 {
                        for w in run.windows(3) {
                            let g = ((w[0] as u32) << 16) | ((w[1] as u32) << 8) | (w[2] as u32);
                            out.push(g);
                        }
                    }
                }
                let cp = ch as u32;
                if cp < NON_ASCII_GRAM_TAG {
                    out.push(NON_ASCII_GRAM_TAG | cp);
                }
            }
        }
        if let Some(start) = ascii_run_start {
            let run = &bytes[start..];
            if run.len() >= 3 {
                for w in run.windows(3) {
                    let g = ((w[0] as u32) << 16) | ((w[1] as u32) << 8) | (w[2] as u32);
                    out.push(g);
                }
            }
        }
    }
    if out.len() > 1 {
        out.sort_unstable();
        out.dedup();
    }
}

/// Builds a FlatCsrIndex in parallel from an indexed item slice by:
/// 1. Each worker extracts `(key << 32) | item_id` into a local `Vec<u64>` and sorts it in parallel.
/// 2. A zero-copy streaming k-way merge packs the sorted pairs directly into `(keys, offsets, postings)`.
fn build_flat_csr_parallel<T, F>(
    items: &[T],
    worker_count: usize,
    cancel: &AtomicBool,
    extract_fn: F,
) -> FlatCsrIndex
where
    T: Sync,
    F: Fn(u32, &T, &mut Vec<u32>) + Sync,
{
    let n = items.len();
    if n == 0 || cancel.load(Ordering::Relaxed) {
        return FlatCsrIndex::default();
    }

    let workers = if n < 8_192 { 1 } else { worker_count.clamp(1, 6) };
    let chunk_size = n.div_ceil(workers);

    let mut sorted_chunks: Vec<Vec<u64>> = Vec::with_capacity(workers);
    if workers == 1 {
        let mut pairs = Vec::with_capacity(n.saturating_mul(6).min(2_000_000));
        let mut grams = Vec::with_capacity(32);
        for (idx, item) in items.iter().enumerate() {
            if idx & 0x3FFF == 0 && cancel.load(Ordering::Relaxed) {
                return FlatCsrIndex::default();
            }
            extract_fn(idx as u32, item, &mut grams);
            for &g in &grams {
                pairs.push(((g as u64) << 32) | (idx as u64));
            }
        }
        pairs.sort_unstable();
        sorted_chunks.push(pairs);
    } else {
        thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            for (c_idx, slice) in items.chunks(chunk_size).enumerate() {
                let base_id = (c_idx * chunk_size) as u32;
                let extract_ref = &extract_fn;
                handles.push(scope.spawn(move || {
                    let mut pairs = Vec::with_capacity(slice.len().saturating_mul(6).min(1_000_000));
                    let mut grams = Vec::with_capacity(32);
                    for (local_i, item) in slice.iter().enumerate() {
                        if local_i & 0x3FFF == 0 && cancel.load(Ordering::Relaxed) {
                            return Vec::new();
                        }
                        let id = base_id + local_i as u32;
                        extract_ref(id, item, &mut grams);
                        for &g in &grams {
                            pairs.push(((g as u64) << 32) | (id as u64));
                        }
                    }
                    pairs.sort_unstable();
                    pairs
                }));
            }
            for h in handles {
                if let Ok(part) = h.join() {
                    if !part.is_empty() {
                        sorted_chunks.push(part);
                    }
                }
            }
        });
    }

    if cancel.load(Ordering::Relaxed) {
        return FlatCsrIndex::default();
    }

    let total_pairs: usize = sorted_chunks.iter().map(|c| c.len()).sum();
    if total_pairs == 0 {
        return FlatCsrIndex::default();
    }

    let mut keys: Vec<u32> = Vec::with_capacity((total_pairs / 16).clamp(64, 131_072));
    let mut offsets: Vec<u32> = Vec::with_capacity(keys.capacity() + 1);
    let mut postings: Vec<u32> = Vec::with_capacity(total_pairs);
    offsets.push(0);

    let mut cursors: Vec<usize> = vec![0; sorted_chunks.len()];
    let mut last_pair: Option<u64> = None;
    let mut current_key: Option<u32> = None;

    loop {
        let mut best_chunk: Option<usize> = None;
        let mut best_val = u64::MAX;
        for ci in 0..sorted_chunks.len() {
            let pos = cursors[ci];
            if pos < sorted_chunks[ci].len() {
                let v = sorted_chunks[ci][pos];
                if v < best_val {
                    best_val = v;
                    best_chunk = Some(ci);
                }
            }
        }
        let Some(ci) = best_chunk else {
            break;
        };
        cursors[ci] += 1;

        if last_pair == Some(best_val) {
            continue;
        }
        last_pair = Some(best_val);

        let key = (best_val >> 32) as u32;
        let id = (best_val & 0xFFFF_FFFF) as u32;

        if current_key != Some(key) {
            if current_key.is_some() {
                offsets.push(postings.len() as u32);
            }
            keys.push(key);
            current_key = Some(key);
        }
        postings.push(id);
    }

    if current_key.is_some() {
        offsets.push(postings.len() as u32);
    }

    keys.shrink_to_fit();
    offsets.shrink_to_fit();
    postings.shrink_to_fit();

    FlatCsrIndex {
        keys,
        offsets,
        postings,
    }
}

/// Builds the lexicographically sorted prefix tree (`Vec<u32>`) in parallel.
fn build_prefix_tree_parallel(
    entries: &[IndexedEntry],
    worker_count: usize,
    cancel: &AtomicBool,
) -> Vec<u32> {
    let n = entries.len();
    if n == 0 || cancel.load(Ordering::Relaxed) {
        return Vec::new();
    }

    let cmp_ids = |&a: &u32, &b: &u32| {
        entries[a as usize]
            .name_lower
            .cmp(&entries[b as usize].name_lower)
            .then_with(|| a.cmp(&b))
    };

    let workers = if n < 16_384 { 1 } else { worker_count.clamp(1, 6) };
    if workers == 1 {
        let mut ids: Vec<u32> = (0..n as u32).collect();
        ids.sort_unstable_by(cmp_ids);
        return ids;
    }

    let chunk_size = n.div_ceil(workers);
    let mut sorted_chunks: Vec<Vec<u32>> = Vec::with_capacity(workers);

    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(workers);
        for c_idx in 0..workers {
            let start = c_idx * chunk_size;
            if start >= n {
                break;
            }
            let end = (start + chunk_size).min(n);
            handles.push(scope.spawn(move || {
                let mut part: Vec<u32> = (start as u32..end as u32).collect();
                part.sort_unstable_by(|&a, &b| {
                    entries[a as usize]
                        .name_lower
                        .cmp(&entries[b as usize].name_lower)
                        .then_with(|| a.cmp(&b))
                });
                part
            }));
        }
        for h in handles {
            if let Ok(part) = h.join() {
                if !part.is_empty() {
                    sorted_chunks.push(part);
                }
            }
        }
    });

    if cancel.load(Ordering::Relaxed) {
        return Vec::new();
    }

    // Streaming k-way merge (W <= 6)
    let mut out = Vec::with_capacity(n);
    let mut cursors = vec![0usize; sorted_chunks.len()];
    loop {
        let mut best_ci: Option<usize> = None;
        let mut best_id: u32 = 0;
        for ci in 0..sorted_chunks.len() {
            let pos = cursors[ci];
            if pos < sorted_chunks[ci].len() {
                let cand = sorted_chunks[ci][pos];
                match best_ci {
                    None => {
                        best_ci = Some(ci);
                        best_id = cand;
                    }
                    Some(_) => {
                        if cmp_ids(&cand, &best_id) == std::cmp::Ordering::Less {
                            best_ci = Some(ci);
                            best_id = cand;
                        }
                    }
                }
            }
        }
        let Some(ci) = best_ci else {
            break;
        };
        cursors[ci] += 1;
        out.push(best_id);
    }
    out
}

/// Builds the Directory Tree -> children CSR (`dir_entry_offsets`, `dir_entry_ids`).
fn build_dir_children_csr(num_dirs: usize, entries: &[IndexedEntry]) -> (Vec<u32>, Vec<u32>) {
    let mut counts = vec![0u32; num_dirs];
    for e in entries {
        let d = e.dir_id as usize;
        if d < num_dirs {
            counts[d] += 1;
        }
    }
    let mut offsets = Vec::with_capacity(num_dirs + 1);
    let mut acc = 0u32;
    offsets.push(0);
    for &c in &counts {
        acc += c;
        offsets.push(acc);
    }
    let mut ids = vec![0u32; acc as usize];
    let mut write_pos = offsets[..num_dirs].to_vec();
    for (idx, e) in entries.iter().enumerate() {
        let d = e.dir_id as usize;
        if d < num_dirs {
            let p = write_pos[d] as usize;
            ids[p] = idx as u32;
            write_pos[d] += 1;
        }
    }
    (offsets, ids)
}

/// Galloping + two-pointer sorted `u32` posting list intersection.
fn intersect_sorted_u32(acc: &mut Vec<u32>, other: &[u32]) {
    if acc.is_empty() || other.is_empty() {
        acc.clear();
        return;
    }
    let mut write = 0usize;
    if other.len() > acc.len().saturating_mul(8) {
        // Galloping binary search: O(|acc| * log(|other|))
        let mut lo = 0usize;
        for read in 0..acc.len() {
            let target = acc[read];
            if lo >= other.len() {
                break;
            }
            // Exponential gallop from `lo`
            let mut step = 1usize;
            while lo + step < other.len() && other[lo + step] < target {
                lo += step;
                step <<= 1;
            }
            let hi = (lo + step + 1).min(other.len());
            match other[lo..hi].binary_search(&target) {
                Ok(rel) => {
                    acc[write] = target;
                    write += 1;
                    lo = lo + rel + 1;
                }
                Err(rel) => {
                    lo += rel;
                }
            }
        }
    } else {
        // Linear two-pointer merge: O(|acc| + |other|)
        let mut j = 0usize;
        for read in 0..acc.len() {
            let target = acc[read];
            while j < other.len() && other[j] < target {
                j += 1;
            }
            if j == other.len() {
                break;
            }
            if other[j] == target {
                acc[write] = target;
                write += 1;
                j += 1;
            }
        }
    }
    acc.truncate(write);
}

fn union_sorted_slices(slices: &[&[u32]]) -> Vec<u32> {
    if slices.is_empty() {
        return Vec::new();
    }
    if slices.len() == 1 {
        return slices[0].to_vec();
    }
    let total: usize = slices.iter().map(|s| s.len()).sum();
    let mut out = Vec::with_capacity(total);
    for s in slices {
        out.extend_from_slice(s);
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Complete immutable search index snapshot holding the Directory Tree,
/// compact Entry Table, O(log N) Prefix Tree, and Flat CSR Inverted Indices.
struct SearchIndexSnapshot {
    ext_table: Vec<String>,
    ext_map: HashMap<String, u16>,
    dirs: Vec<DirNode>,
    entries: Vec<IndexedEntry>,
    dir_entry_offsets: Vec<u32>,
    dir_entry_ids: Vec<u32>,
    prefix_tree: Vec<u32>,
    gram_index: FlatCsrIndex,
    dir_gram_index: FlatCsrIndex,
    ext_index: FlatCsrIndex,
}

impl SearchIndexSnapshot {
    fn empty() -> Self {
        let mut ext_map = HashMap::new();
        ext_map.insert(String::new(), 0);
        Self {
            ext_table: vec![String::new()],
            ext_map,
            dirs: Vec::new(),
            entries: Vec::new(),
            dir_entry_offsets: vec![0],
            dir_entry_ids: Vec::new(),
            prefix_tree: Vec::new(),
            gram_index: FlatCsrIndex::default(),
            dir_gram_index: FlatCsrIndex::default(),
            ext_index: FlatCsrIndex::default(),
        }
    }

    fn build(
        ext_table: Vec<String>,
        dirs: Vec<DirNode>,
        entries: Vec<IndexedEntry>,
        cancel: &AtomicBool,
    ) -> Self {
        let mut ext_map = HashMap::with_capacity(ext_table.len());
        for (i, ext) in ext_table.iter().enumerate() {
            ext_map.insert(ext.clone(), i as u16);
        }
        let worker_count = thread::available_parallelism()
            .map(|n| n.get().clamp(2, 6))
            .unwrap_or(4);

        let (dir_entry_offsets, dir_entry_ids) = build_dir_children_csr(dirs.len(), &entries);
        let prefix_tree = build_prefix_tree_parallel(&entries, worker_count, cancel);
        let gram_index = build_flat_csr_parallel(&entries, worker_count, cancel, |_id, e, out| {
            extract_grams_into(&e.name_lower, out);
        });
        let dir_gram_index = build_flat_csr_parallel(&dirs, worker_count, cancel, |_id, d, out| {
            extract_grams_into(&d.path_lower, out);
        });
        let ext_index = build_flat_csr_parallel(&entries, worker_count, cancel, |_id, e, out| {
            out.clear();
            if !e.is_dir && e.ext_id != 0 {
                out.push(e.ext_id as u32);
            }
        });

        Self {
            ext_table,
            ext_map,
            dirs,
            entries,
            dir_entry_offsets,
            dir_entry_ids,
            prefix_tree,
            gram_index,
            dir_gram_index,
            ext_index,
        }
    }

    #[inline]
    fn dir_of(&self, entry: &IndexedEntry) -> &DirNode {
        &self.dirs[entry.dir_id as usize]
    }

    #[inline]
    fn ext_of(&self, entry: &IndexedEntry) -> &str {
        self.ext_table
            .get(entry.ext_id as usize)
            .map(String::as_str)
            .unwrap_or("")
    }

    #[inline]
    fn entries_in_dir(&self, dir_id: u32) -> &[u32] {
        let d = dir_id as usize;
        if d + 1 >= self.dir_entry_offsets.len() {
            return &[];
        }
        let start = self.dir_entry_offsets[d] as usize;
        let end = self.dir_entry_offsets[d + 1] as usize;
        &self.dir_entry_ids[start..end]
    }

    /// O(log N) prefix range query on the sorted `prefix_tree`.
    fn prefix_range(&self, prefix_lower: &str) -> &[u32] {
        if self.prefix_tree.is_empty() || prefix_lower.is_empty() {
            return &[];
        }
        let lo = self
            .prefix_tree
            .partition_point(|&id| self.entries[id as usize].name_lower.as_str() < prefix_lower);
        if lo >= self.prefix_tree.len() {
            return &[];
        }
        let hi_rel = self.prefix_tree[lo..].partition_point(|&id| {
            self.entries[id as usize]
                .name_lower
                .starts_with(prefix_lower)
        });
        &self.prefix_tree[lo..lo + hi_rel]
    }

    fn resolve_ext_ids(&self, exts: &[String]) -> Vec<u16> {
        exts.iter()
            .filter_map(|e| self.ext_map.get(e).copied())
            .collect()
    }

    fn to_dto(&self, idx: usize, score: f64) -> SearchEntryDto {
        let item = &self.entries[idx];
        let dir = self.dir_of(item);
        SearchEntryDto {
            name: item.name.clone(),
            path: join_dir_and_name(&dir.path, &item.name),
            parent_dir: dir.path.clone(),
            is_dir: item.is_dir,
            ext: self.ext_of(item).to_string(),
            size: item.size as f64,
            modified_ms: item.modified_ms as f64,
            score,
        }
    }
}

/// Raw entry produced during filesystem directory walks before packing into `SearchIndexSnapshot`.
struct RawWalkEntry {
    name: String,
    dir_path: String,
    is_dir: bool,
    ext: String,
    size: u64,
    modified_ms: u64,
}

fn build_snapshot_from_walk(
    dir_mtimes: &HashMap<String, u64>,
    raw_entries: Vec<RawWalkEntry>,
    cancel: &AtomicBool,
) -> SearchIndexSnapshot {
    let mut dirs: Vec<DirNode> = Vec::with_capacity(dir_mtimes.len() + 64);
    let mut dir_to_id: HashMap<String, u32> = HashMap::with_capacity(dir_mtimes.len() + 64);

    // Insert all known directories first
    let mut dir_keys: Vec<(&String, u64)> = dir_mtimes.iter().map(|(k, &v)| (k, v)).collect();
    dir_keys.sort_unstable_by(|a, b| a.0.len().cmp(&b.0.len()).then_with(|| a.0.cmp(b.0)));
    for (path, mtime) in dir_keys {
        let id = dirs.len() as u32;
        dir_to_id.insert(path.clone(), id);
        dirs.push(DirNode::new(path.clone(), u32::MAX, mtime));
    }

    // Intern extensions into compact u16 table
    let mut ext_table: Vec<String> = vec![String::new()];
    let mut ext_map: HashMap<String, u16> = HashMap::new();
    ext_map.insert(String::new(), 0);

    let mut entries: Vec<IndexedEntry> = Vec::with_capacity(raw_entries.len());
    for raw in raw_entries {
        let dir_id = if let Some(&id) = dir_to_id.get(&raw.dir_path) {
            id
        } else {
            let id = dirs.len() as u32;
            dir_to_id.insert(raw.dir_path.clone(), id);
            dirs.push(DirNode::new(raw.dir_path.clone(), u32::MAX, 0));
            id
        };

        let ext_id = if raw.is_dir || raw.ext.is_empty() {
            0
        } else if let Some(&id) = ext_map.get(&raw.ext) {
            id
        } else if ext_table.len() < u16::MAX as usize {
            let id = ext_table.len() as u16;
            ext_table.push(raw.ext.clone());
            ext_map.insert(raw.ext, id);
            id
        } else {
            0
        };

        let name_lower = to_lowercase_fast(&raw.name);
        entries.push(IndexedEntry {
            name: raw.name,
            name_lower,
            dir_id,
            ext_id,
            size: raw.size,
            modified_ms: raw.modified_ms,
            is_dir: raw.is_dir,
        });
    }

    // Link Directory Tree parent_id pointers
    for i in 0..dirs.len() {
        let parent = parent_dir_slice(&dirs[i].path);
        if !parent.is_empty() && parent != dirs[i].path {
            if let Some(&pid) = dir_to_id.get(parent) {
                dirs[i].parent_id = pid;
            }
        }
    }

    SearchIndexSnapshot::build(ext_table, dirs, entries, cancel)
}

// ============================================================================
// DTOs
// ============================================================================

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
    index_path: String,
    index_algorithm: String,
    dir_node_count: usize,
    gram_bucket_count: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

// ============================================================================
// Binary Persistence (OBOXIDX3 inside <extension_dir>/index/file-index.idx)
// + Automatic Migration from Legacy V1/V2 Cache
// ============================================================================

struct PersistedMeta {
    last_full_build_ms: u64,
    last_build_ms: u64,
    last_build_mode: u8,
    last_duration_ms: f64,
    last_added: usize,
    last_updated: usize,
    last_removed: usize,
    roots: Vec<String>,
    snapshot: SearchIndexSnapshot,
}

fn write_u8<W: Write>(w: &mut W, v: u8) -> std::io::Result<()> {
    w.write_all(&[v])
}

fn write_u16<W: Write>(w: &mut W, v: u16) -> std::io::Result<()> {
    w.write_all(&v.to_le_bytes())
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

fn write_u32_slice<W: Write>(w: &mut W, slice: &[u32]) -> std::io::Result<()> {
    write_u32(w, slice.len() as u32)?;
    let mut buf = [0u8; 64 * 1024];
    let mut offset = 0usize;
    while offset < slice.len() {
        let take = (buf.len() / 4).min(slice.len() - offset);
        for i in 0..take {
            let le = slice[offset + i].to_le_bytes();
            let b = i * 4;
            buf[b..b + 4].copy_from_slice(&le);
        }
        w.write_all(&buf[..take * 4])?;
        offset += take;
    }
    Ok(())
}

fn write_csr<W: Write>(w: &mut W, csr: &FlatCsrIndex) -> std::io::Result<()> {
    write_u32_slice(w, &csr.keys)?;
    write_u32_slice(w, &csr.offsets)?;
    write_u32_slice(w, &csr.postings)
}

fn read_u8<R: Read>(r: &mut R) -> std::io::Result<u8> {
    let mut buf = [0u8; 1];
    r.read_exact(&mut buf)?;
    Ok(buf[0])
}

fn read_u16<R: Read>(r: &mut R) -> std::io::Result<u16> {
    let mut buf = [0u8; 2];
    r.read_exact(&mut buf)?;
    Ok(u16::from_le_bytes(buf))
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

fn read_u32_vec<R: Read>(r: &mut R, cancel: &AtomicBool) -> std::io::Result<Vec<u32>> {
    let len = read_u32(r)? as usize;
    if len > MAX_U32_ARRAY_LEN {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "u32 array exceeds safety limit",
        ));
    }
    let mut out = Vec::with_capacity(len);
    let mut buf = [0u8; 64 * 1024];
    let mut remaining = len;
    while remaining > 0 {
        if cancel.load(Ordering::Relaxed) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::Interrupted,
                "Cancelled",
            ));
        }
        let take = (buf.len() / 4).min(remaining);
        r.read_exact(&mut buf[..take * 4])?;
        for chunk in buf[..take * 4].chunks_exact(4) {
            out.push(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
        }
        remaining -= take;
    }
    Ok(out)
}

fn read_csr<R: Read>(r: &mut R, cancel: &AtomicBool) -> std::io::Result<FlatCsrIndex> {
    let keys = read_u32_vec(r, cancel)?;
    let offsets = read_u32_vec(r, cancel)?;
    let postings = read_u32_vec(r, cancel)?;
    if offsets.len() != keys.len() + 1 && !(keys.is_empty() && offsets.is_empty()) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "Corrupt CSR offsets",
        ));
    }
    Ok(FlatCsrIndex {
        keys,
        offsets,
        postings,
    })
}

fn save_index_v3(
    index_dir: &Path,
    last_full_build_ms: u64,
    last_build_ms: u64,
    last_build_mode: u8,
    last_duration_ms: f64,
    last_added: usize,
    last_updated: usize,
    last_removed: usize,
    roots: &[String],
    snap: &SearchIndexSnapshot,
) -> Result<(), String> {
    fs::create_dir_all(index_dir).map_err(|e| format!("create index dir failed: {e}"))?;
    let idx_path = index_dir.join(INDEX_TABLE_FILENAME);
    let tmp_path = index_dir.join(format!("{INDEX_TABLE_FILENAME}.tmp"));

    {
        let file = File::create(&tmp_path).map_err(|e| format!("create temp index failed: {e}"))?;
        let mut w = BufWriter::with_capacity(512 * 1024, file);

        w.write_all(INDEX_MAGIC_V3).map_err(|e| e.to_string())?;
        write_u32(&mut w, INDEX_FORMAT_VERSION_V3).map_err(|e| e.to_string())?;
        write_u64(&mut w, last_full_build_ms).map_err(|e| e.to_string())?;
        write_u64(&mut w, last_build_ms).map_err(|e| e.to_string())?;
        write_u8(&mut w, last_build_mode).map_err(|e| e.to_string())?;
        write_f64(&mut w, last_duration_ms).map_err(|e| e.to_string())?;
        write_u64(&mut w, last_added as u64).map_err(|e| e.to_string())?;
        write_u64(&mut w, last_updated as u64).map_err(|e| e.to_string())?;
        write_u64(&mut w, last_removed as u64).map_err(|e| e.to_string())?;

        write_u32(&mut w, roots.len() as u32).map_err(|e| e.to_string())?;
        for r in roots {
            write_str(&mut w, r).map_err(|e| e.to_string())?;
        }

        // Extension table
        write_u32(&mut w, snap.ext_table.len() as u32).map_err(|e| e.to_string())?;
        for ext in &snap.ext_table {
            write_str(&mut w, ext).map_err(|e| e.to_string())?;
        }

        // Directory Tree
        write_u32(&mut w, snap.dirs.len() as u32).map_err(|e| e.to_string())?;
        for d in &snap.dirs {
            write_str(&mut w, &d.path).map_err(|e| e.to_string())?;
            write_u32(&mut w, d.parent_id).map_err(|e| e.to_string())?;
            write_u64(&mut w, d.mtime_ms).map_err(|e| e.to_string())?;
        }

        // Compact Entry Table
        write_u32(&mut w, snap.entries.len() as u32).map_err(|e| e.to_string())?;
        for e in &snap.entries {
            write_str(&mut w, &e.name).map_err(|e| e.to_string())?;
            write_u32(&mut w, e.dir_id).map_err(|e| e.to_string())?;
            write_u16(&mut w, e.ext_id).map_err(|e| e.to_string())?;
            write_u8(&mut w, if e.is_dir { 1 } else { 0 }).map_err(|e| e.to_string())?;
            write_u64(&mut w, e.size).map_err(|e| e.to_string())?;
            write_u64(&mut w, e.modified_ms).map_err(|e| e.to_string())?;
        }

        // Pre-built Directory Tree children CSR, Prefix Tree, and Inverted Indices
        write_u32_slice(&mut w, &snap.dir_entry_offsets).map_err(|e| e.to_string())?;
        write_u32_slice(&mut w, &snap.dir_entry_ids).map_err(|e| e.to_string())?;
        write_u32_slice(&mut w, &snap.prefix_tree).map_err(|e| e.to_string())?;
        write_csr(&mut w, &snap.gram_index).map_err(|e| e.to_string())?;
        write_csr(&mut w, &snap.dir_gram_index).map_err(|e| e.to_string())?;
        write_csr(&mut w, &snap.ext_index).map_err(|e| e.to_string())?;

        w.flush().map_err(|e| e.to_string())?;
    }

    if fs::rename(&tmp_path, &idx_path).is_err() {
        let _ = fs::remove_file(&idx_path);
        fs::rename(&tmp_path, &idx_path)
            .map_err(|e| format!("replace index table failed: {e}"))?;
    }

    // Write human-readable index table manifest alongside the binary index file
    let meta_path = index_dir.join(INDEX_META_FILENAME);
    let meta_tmp = index_dir.join(format!("{INDEX_META_FILENAME}.tmp"));
    let meta_json = json!({
        "format": "OBOXIDX3",
        "version": "1.0.1",
        "algorithm": INDEX_ALGORITHM_NAME,
        "indexFile": INDEX_TABLE_FILENAME,
        "entryCount": snap.entries.len(),
        "dirNodeCount": snap.dirs.len(),
        "prefixTreeSize": snap.prefix_tree.len(),
        "trigramBucketCount": snap.gram_index.bucket_count(),
        "trigramPostingCount": snap.gram_index.posting_count(),
        "dirTrigramBucketCount": snap.dir_gram_index.bucket_count(),
        "extBucketCount": snap.ext_index.bucket_count(),
        "roots": roots,
        "lastFullBuildAt": last_full_build_ms,
        "lastBuildAt": last_build_ms,
        "lastBuildMode": last_mode_to_str(last_build_mode),
        "lastDurationMs": last_duration_ms,
        "addedCount": last_added,
        "updatedCount": last_updated,
        "removedCount": last_removed
    });
    if let Ok(pretty) = serde_json::to_string_pretty(&meta_json) {
        if fs::write(&meta_tmp, pretty).is_ok() {
            if fs::rename(&meta_tmp, &meta_path).is_err() {
                let _ = fs::remove_file(&meta_path);
                let _ = fs::rename(&meta_tmp, &meta_path);
            }
        }
    }

    Ok(())
}

fn load_index_v3(idx_path: &Path, cancel: &AtomicBool) -> Option<PersistedMeta> {
    let file = File::open(idx_path).ok()?;
    let mut r = BufReader::with_capacity(512 * 1024, file);

    let mut magic = [0u8; 8];
    r.read_exact(&mut magic).ok()?;
    let version = read_u32(&mut r).ok()?;
    if &magic != INDEX_MAGIC_V3 || version != INDEX_FORMAT_VERSION_V3 {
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

    let ext_len = read_u32(&mut r).ok()? as usize;
    if ext_len > u16::MAX as usize + 1 {
        return None;
    }
    let mut ext_table = Vec::with_capacity(ext_len);
    let mut ext_map = HashMap::with_capacity(ext_len);
    for i in 0..ext_len {
        let s = read_str(&mut r).ok()?;
        ext_map.insert(s.clone(), i as u16);
        ext_table.push(s);
    }

    let dirs_len = read_u32(&mut r).ok()? as usize;
    if dirs_len > MAX_INDEX_ENTRIES {
        return None;
    }
    let mut raw_dirs: Vec<(String, u32, u64)> = Vec::with_capacity(dirs_len);
    for i in 0..dirs_len {
        if i & 0x3FFF == 0 && cancel.load(Ordering::Relaxed) {
            return None;
        }
        let path = read_str(&mut r).ok()?;
        let parent_id = read_u32(&mut r).ok()?;
        let mtime_ms = read_u64(&mut r).ok()?;
        raw_dirs.push((path, parent_id, mtime_ms));
    }

    let entries_len = read_u32(&mut r).ok()? as usize;
    if entries_len > MAX_INDEX_ENTRIES {
        return None;
    }
    struct DiskEntryRaw {
        name: String,
        dir_id: u32,
        ext_id: u16,
        is_dir: bool,
        size: u64,
        modified_ms: u64,
    }
    let mut raw_entries: Vec<DiskEntryRaw> = Vec::with_capacity(entries_len);
    for i in 0..entries_len {
        if i & 0x3FFF == 0 && cancel.load(Ordering::Relaxed) {
            return None;
        }
        let name = read_str(&mut r).ok()?;
        let dir_id = read_u32(&mut r).ok()?;
        let ext_id = read_u16(&mut r).ok()?;
        let is_dir = read_u8(&mut r).ok()? != 0;
        let size = read_u64(&mut r).ok()?;
        let modified_ms = read_u64(&mut r).ok()?;
        if dir_id as usize >= dirs_len {
            return None;
        }
        raw_entries.push(DiskEntryRaw {
            name,
            dir_id,
            ext_id,
            is_dir,
            size,
            modified_ms,
        });
    }

    let dir_entry_offsets = read_u32_vec(&mut r, cancel).ok()?;
    let dir_entry_ids = read_u32_vec(&mut r, cancel).ok()?;
    let prefix_tree = read_u32_vec(&mut r, cancel).ok()?;
    let gram_index = read_csr(&mut r, cancel).ok()?;
    let dir_gram_index = read_csr(&mut r, cancel).ok()?;
    let ext_index = read_csr(&mut r, cancel).ok()?;

    if cancel.load(Ordering::Relaxed) || prefix_tree.len() != entries_len {
        return None;
    }

    let dirs: Vec<DirNode> = raw_dirs
        .into_iter()
        .map(|(p, pid, m)| DirNode::new(p, pid, m))
        .collect();

    let worker_count = thread::available_parallelism()
        .map(|n| n.get().clamp(2, 6))
        .unwrap_or(4);
    let entries: Vec<IndexedEntry> = if raw_entries.len() < 16_384 || worker_count <= 1 {
        raw_entries
            .into_iter()
            .map(|e| {
                let name_lower = to_lowercase_fast(&e.name);
                IndexedEntry {
                    name: e.name,
                    name_lower,
                    dir_id: e.dir_id,
                    ext_id: e.ext_id,
                    size: e.size,
                    modified_ms: e.modified_ms,
                    is_dir: e.is_dir,
                }
            })
            .collect()
    } else {
        let total = raw_entries.len();
        let chunk_size = total.div_ceil(worker_count);
        let mut chunks: Vec<Vec<DiskEntryRaw>> = Vec::with_capacity(worker_count);
        let mut iter = raw_entries.into_iter();
        loop {
            let chunk: Vec<DiskEntryRaw> = iter.by_ref().take(chunk_size).collect();
            if chunk.is_empty() {
                break;
            }
            chunks.push(chunk);
        }
        let mut parts: Vec<Vec<IndexedEntry>> = Vec::with_capacity(chunks.len());
        thread::scope(|scope| {
            let mut handles = Vec::with_capacity(chunks.len());
            for chunk in chunks {
                handles.push(scope.spawn(move || {
                    chunk
                        .into_iter()
                        .map(|e| {
                            let name_lower = to_lowercase_fast(&e.name);
                            IndexedEntry {
                                name: e.name,
                                name_lower,
                                dir_id: e.dir_id,
                                ext_id: e.ext_id,
                                size: e.size,
                                modified_ms: e.modified_ms,
                                is_dir: e.is_dir,
                            }
                        })
                        .collect::<Vec<_>>()
                }));
            }
            for h in handles {
                if let Ok(p) = h.join() {
                    parts.push(p);
                }
            }
        });
        let mut merged = Vec::with_capacity(total);
        for mut p in parts {
            merged.append(&mut p);
        }
        merged
    };

    Some(PersistedMeta {
        last_full_build_ms,
        last_build_ms,
        last_build_mode,
        last_duration_ms,
        last_added,
        last_updated,
        last_removed,
        roots,
        snapshot: SearchIndexSnapshot {
            ext_table,
            ext_map,
            dirs,
            entries,
            dir_entry_offsets,
            dir_entry_ids,
            prefix_tree,
            gram_index,
            dir_gram_index,
            ext_index,
        },
    })
}

/// Migrates legacy `OBOXIDX1` / `OBOXIDX2` cache files into the new `OBOXIDX3` tree + inverted index.
fn load_legacy_index_and_upgrade(cache_path: &Path, cancel: &AtomicBool) -> Option<PersistedMeta> {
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
        if i & 0x3FFF == 0 && cancel.load(Ordering::Relaxed) {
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
        let dir_path = parent_dir_slice(&path).to_string();
        raw_entries.push(RawWalkEntry {
            name,
            dir_path,
            is_dir,
            ext,
            size,
            modified_ms,
        });
    }

    if cancel.load(Ordering::Relaxed) {
        return None;
    }

    let snapshot = build_snapshot_from_walk(&dir_mtimes, raw_entries, cancel);
    if cancel.load(Ordering::Relaxed) {
        return None;
    }

    Some(PersistedMeta {
        last_full_build_ms,
        last_build_ms,
        last_build_mode,
        last_duration_ms,
        last_added,
        last_updated,
        last_removed,
        roots,
        snapshot,
    })
}

// ============================================================================
// FileSearchEngine
// ============================================================================

struct FileSearchEngine {
    snapshot: RwLock<Arc<SearchIndexSnapshot>>,
    roots: RwLock<Vec<String>>,
    configured_roots: RwLock<Option<Vec<String>>>,
    index_dir: RwLock<PathBuf>,
    legacy_storage_dir: RwLock<PathBuf>,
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
            snapshot: RwLock::new(Arc::new(SearchIndexSnapshot::empty())),
            roots: RwLock::new(Vec::new()),
            configured_roots: RwLock::new(None),
            index_dir: RwLock::new(resolve_index_dir("", "")),
            legacy_storage_dir: RwLock::new(resolve_legacy_storage_dir("")),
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

    fn current_index_dir(&self) -> PathBuf {
        self.index_dir
            .read()
            .map(|g| g.clone())
            .unwrap_or_else(|_| resolve_index_dir("", ""))
    }

    fn index_file_path(&self) -> PathBuf {
        self.current_index_dir().join(INDEX_TABLE_FILENAME)
    }

    fn legacy_cache_path(&self) -> PathBuf {
        self.legacy_storage_dir
            .read()
            .map(|g| g.join(LEGACY_CACHE_FILENAME))
            .unwrap_or_else(|_| resolve_legacy_storage_dir("").join(LEGACY_CACHE_FILENAME))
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
        let (dir_node_count, gram_bucket_count) = self
            .snapshot
            .read()
            .map(|g| (g.dirs.len(), g.gram_index.bucket_count()))
            .unwrap_or((0, 0));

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
            index_path: self.index_file_path().to_string_lossy().into_owned(),
            index_algorithm: INDEX_ALGORITHM_NAME.to_string(),
            dir_node_count,
            gram_bucket_count,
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
        extension_path_raw: &str,
        storage_dir_raw: &str,
        custom_roots: Option<Vec<String>>,
        daily_auto_enabled: bool,
    ) {
        self.stopping.store(false, Ordering::SeqCst);
        let resolved_idx_dir = resolve_index_dir(extension_path_raw, storage_dir_raw);
        let resolved_legacy_dir = resolve_legacy_storage_dir(storage_dir_raw);
        if let Ok(mut guard) = self.index_dir.write() {
            *guard = resolved_idx_dir;
        }
        if let Ok(mut guard) = self.legacy_storage_dir.write() {
            *guard = resolved_legacy_dir;
        }
        if let Ok(mut guard) = self.configured_roots.write() {
            *guard = custom_roots.clone();
        }
        self.daily_auto_enabled
            .store(daily_auto_enabled, Ordering::SeqCst);

        if let Ok(mut stopped) = self.scheduler_stop.0.lock() {
            *stopped = false;
        }

        if !self.scheduler_started.swap(true, Ordering::SeqCst) {
            let eng_sched = Arc::clone(self);
            thread::spawn(move || {
                eng_sched.run_daily_scheduler();
            });
        }

        let eng_init = Arc::clone(self);
        thread::spawn(move || {
            eng_init.background_initialize(custom_roots);
        });
    }

    fn install_loaded_meta(
        self: &Arc<Self>,
        loaded: PersistedMeta,
        custom_roots: Option<Vec<String>>,
        need_resave_v3: bool,
    ) {
        let count = loaded.snapshot.entries.len();
        let loaded_roots = loaded.roots.clone();
        if let Ok(mut snap) = self.snapshot.write() {
            *snap = Arc::new(loaded.snapshot);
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

        if need_resave_v3 && !self.stopping.load(Ordering::SeqCst) {
            self.persist_current_index();
        }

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
    }

    fn background_initialize(self: &Arc<Self>, custom_roots: Option<Vec<String>>) {
        if self.stopping.load(Ordering::SeqCst) {
            return;
        }
        if self.has_full_index.load(Ordering::SeqCst) {
            self.maybe_trigger_daily_incremental(custom_roots);
            return;
        }

        // 1. Try loading pre-built OBOXIDX3 index table from `<extension_dir>/index/file-index.idx`
        let idx_path = self.index_file_path();
        if let Some(loaded) = load_index_v3(&idx_path, &self.stopping) {
            if self.stopping.load(Ordering::SeqCst) {
                return;
            }
            if !loaded.snapshot.entries.is_empty() || loaded.last_full_build_ms > 0 {
                self.install_loaded_meta(loaded, custom_roots, false);
                return;
            }
        }

        // 2. If upgrading from v1.0.0, seamlessly migrate legacy cache into `<extension_dir>/index/`
        let legacy_path = self.legacy_cache_path();
        if let Some(loaded) = load_legacy_index_and_upgrade(&legacy_path, &self.stopping) {
            if self.stopping.load(Ordering::SeqCst) {
                return;
            }
            if !loaded.snapshot.entries.is_empty() || loaded.last_full_build_ms > 0 {
                self.install_loaded_meta(loaded, custom_roots, true);
                return;
            }
        }

        if self.stopping.load(Ordering::SeqCst) {
            return;
        }
        // 3. First run ever: perform one-time full index build in background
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
            if let Ok(mut snap) = self.snapshot.write() {
                *snap = Arc::new(SearchIndexSnapshot::empty());
            }
            self.indexed_count.store(0, Ordering::SeqCst);
            self.ready.store(false, Ordering::SeqCst);
        }
        self.build_mode.store(MODE_FULL, Ordering::SeqCst);
        self.indexing.store(true, Ordering::SeqCst);

        let engine = Arc::clone(self);
        thread::spawn(move || {
            engine.run_full_scan(roots, my_gen);
        });

        self.status()
    }

    fn run_full_scan(self: &Arc<Self>, roots: Vec<PathBuf>, my_gen: u64) {
        let started = Instant::now();

        let queue_state = Arc::new((
            Mutex::new((VecDeque::<(PathBuf, usize)>::new(), 0usize)),
            Condvar::new(),
        ));
        let staged_entries: Arc<Mutex<Vec<RawWalkEntry>>> = Arc::new(Mutex::new(Vec::new()));
        let staged_dir_mtimes: Arc<Mutex<HashMap<String, u64>>> =
            Arc::new(Mutex::new(HashMap::new()));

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
            handles.push(thread::spawn(move || {
                full_worker_loop(engine, q, staged_e, staged_m, my_gen);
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
        let final_raw = staged_entries
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();

        let built = build_snapshot_from_walk(&final_dir_mtimes, final_raw, &self.stopping);
        if self.generation.load(Ordering::SeqCst) != my_gen || self.stopping.load(Ordering::SeqCst)
        {
            return;
        }

        let total_count = built.entries.len();
        if let Ok(mut snap) = self.snapshot.write() {
            *snap = Arc::new(built);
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

        // Zero-copy snapshot of previous tree & entries (never blocks live searches!)
        let prev_snap = match self.snapshot.read() {
            Ok(g) => Arc::clone(&*g),
            Err(_) => Arc::new(SearchIndexSnapshot::empty()),
        };

        // Map existing directory paths -> dir_id (~10x smaller than scanning all files!)
        let mut old_dir_map: HashMap<String, u32> = HashMap::with_capacity(prev_snap.dirs.len());
        for (i, d) in prev_snap.dirs.iter().enumerate() {
            old_dir_map.insert(d.path.clone(), i as u32);
        }
        let old_dir_map = Arc::new(old_dir_map);

        let queue_state = Arc::new((
            Mutex::new((VecDeque::<(PathBuf, usize)>::new(), 0usize)),
            Condvar::new(),
        ));
        let new_entries: Arc<Mutex<Vec<RawWalkEntry>>> =
            Arc::new(Mutex::new(Vec::with_capacity(prev_snap.entries.len())));
        let new_dir_mtimes: Arc<Mutex<HashMap<String, u64>>> =
            Arc::new(Mutex::new(HashMap::with_capacity(prev_snap.dirs.len())));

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
            let snap_ref = Arc::clone(&prev_snap);
            let old_dirs = Arc::clone(&old_dir_map);
            let out_entries = Arc::clone(&new_entries);
            let out_mtimes = Arc::clone(&new_dir_mtimes);
            handles.push(thread::spawn(move || {
                incremental_worker_loop(
                    engine,
                    q,
                    snap_ref,
                    old_dirs,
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

        let final_raw = new_entries
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();
        let final_mtimes = new_dir_mtimes
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();

        let mut deleted_dir_entries = 0usize;
        for (old_id, old_dir) in prev_snap.dirs.iter().enumerate() {
            if !final_mtimes.contains_key(&old_dir.path) {
                deleted_dir_entries =
                    deleted_dir_entries.saturating_add(prev_snap.entries_in_dir(old_id as u32).len());
            }
        }
        if deleted_dir_entries > 0 {
            self.removed_count
                .fetch_add(deleted_dir_entries, Ordering::Relaxed);
        }

        let built = build_snapshot_from_walk(&final_mtimes, final_raw, &self.stopping);
        if self.generation.load(Ordering::SeqCst) != my_gen || self.stopping.load(Ordering::SeqCst)
        {
            return;
        }

        let count = built.entries.len();
        if let Ok(mut snap) = self.snapshot.write() {
            *snap = Arc::new(built);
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
        let snap = match self.snapshot.read() {
            Ok(g) => Arc::clone(&*g),
            Err(_) => return,
        };
        let roots = self.roots.read().map(|g| g.clone()).unwrap_or_default();
        let last_duration_ms = self.last_duration_ms.read().map(|g| *g).unwrap_or(0.0);
        let idx_dir = self.current_index_dir();

        if let Err(err) = save_index_v3(
            &idx_dir,
            self.last_full_build_at.load(Ordering::Relaxed),
            self.last_build_at.load(Ordering::Relaxed),
            self.last_build_mode.load(Ordering::Relaxed),
            last_duration_ms,
            self.added_count.load(Ordering::Relaxed),
            self.updated_count.load(Ordering::Relaxed),
            self.removed_count.load(Ordering::Relaxed),
            &roots,
            &snap,
        ) {
            if let Ok(mut err_slot) = self.last_error.write() {
                *err_slot = Some(format!("Failed to persist index table: {err}"));
            }
        }
    }

    fn flush_raw_batch(
        &self,
        staged: &Mutex<Vec<RawWalkEntry>>,
        batch: &mut Vec<RawWalkEntry>,
        my_gen: u64,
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
            return len < MAX_INDEX_ENTRIES;
        }
        batch.clear();
        true
    }

    /// Sub-millisecond Hybrid Indexed Search:
    ///   - Uses `ext_index` for O(1) extension filtering
    ///   - Uses `prefix_tree` for O(log N) exact/prefix matching
    ///   - Uses `gram_index` (ASCII trigram + CJK/Unicode unigram Flat CSR) with
    ///     rarest-first galloping intersection for substring matching
    ///   - Uses `dir_gram_index` + Directory Tree (`dir_entry_ids`) for path queries
    ///   - Falls back to bounded filename-only fuzzy matching ONLY if indexed hits < limit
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

        let snap = match self.snapshot.read() {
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

        let total_entries = snap.entries.len();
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

        let parsed = parse_query(trimmed);
        let max_results = limit.clamp(1, 500);
        let keep_cap = (max_results * 3).max(96);

        let allowed_ext_ids = snap.resolve_ext_ids(&parsed.exts);
        if !parsed.exts.is_empty() && allowed_ext_ids.is_empty() {
            return SearchResponseDto {
                query: query.to_string(),
                entries: Vec::new(),
                total_matches: 0,
                indexed_count: total_entries,
                indexing,
                build_mode,
                duration_ms: started.elapsed().as_secs_f64() * 1000.0,
            };
        }

        // Fast Path 0: Filter-only query (e.g. `*.pdf`, `ext:rs;ts`, `dir:`, `file:`)
        if parsed.tokens.is_empty() {
            let (scored, total_matches) = search_filter_only(&snap, &parsed, &allowed_ext_ids, max_results);
            let entries = scored
                .into_iter()
                .map(|(score, idx)| snap.to_dto(idx, score))
                .collect();
            return SearchResponseDto {
                query: query.to_string(),
                entries,
                total_matches,
                indexed_count: total_entries,
                indexing: self.indexing.load(Ordering::Relaxed),
                build_mode: mode_to_str(self.build_mode.load(Ordering::Relaxed)).to_string(),
                duration_ms: started.elapsed().as_secs_f64() * 1000.0,
            };
        }

        let has_explicit_path_token = parsed.tokens.iter().any(|t| t.match_path);
        let mut scored: Vec<(f64, usize)> = Vec::with_capacity(keep_cap);
        let mut seen_ids: Vec<usize> = Vec::new();
        let mut total_matches = 0usize;
        let mut cancelled = false;

        // ====================================================================
        // Phase 1: Indexed Filename Search (Prefix Tree + Trigram/CJK Inverted Index)
        // ====================================================================
        if !has_explicit_path_token {
            let (p1_hits, p1_total, p1_cancelled) = search_phase1_filename_indexed(
                &snap,
                &parsed,
                &allowed_ext_ids,
                max_results,
                keep_cap,
                &self.search_seq,
                my_seq,
            );
            cancelled |= p1_cancelled;
            total_matches = total_matches.saturating_add(p1_total);
            for hit in p1_hits {
                seen_ids.push(hit.1);
                scored.push(hit);
            }
        }

        // ====================================================================
        // Phase 2: Directory Tree + Directory Gram Index Search
        // Runs for explicit `path:` / `a/b` queries, OR when filename search found < max_results
        // ====================================================================
        let want_path_phase = !cancelled
            && (has_explicit_path_token
                || (scored.len() < max_results
                    && parsed.tokens.iter().any(|t| t.text.len() >= 2)));

        if want_path_phase {
            let (p2_hits, p2_total, p2_cancelled) = search_phase2_directory_tree(
                &snap,
                &parsed,
                &allowed_ext_ids,
                keep_cap,
                &self.search_seq,
                my_seq,
            );
            cancelled |= p2_cancelled;
            for hit in p2_hits {
                if !seen_ids.contains(&hit.1) {
                    seen_ids.push(hit.1);
                    scored.push(hit);
                    total_matches = total_matches.saturating_add(1);
                }
            }
            if has_explicit_path_token {
                total_matches = total_matches.max(p2_total);
            }
        }

        // ====================================================================
        // Phase 3: Bounded Filename-Only Fuzzy Fallback (only if still < max_results)
        // ====================================================================
        let can_fuzzy = !cancelled
            && scored.len() < max_results
            && !has_explicit_path_token
            && parsed.tokens.iter().all(|t| t.text.len() >= 2);

        if can_fuzzy {
            let fuzzy_need = max_results.saturating_sub(scored.len()).max(16);
            let (fuzzy_hits, fuzzy_total) = search_phase3_fuzzy_fallback(
                &snap,
                &parsed,
                &allowed_ext_ids,
                fuzzy_need * 2,
                &self.search_seq,
                my_seq,
            );
            total_matches = total_matches.saturating_add(fuzzy_total);
            for hit in fuzzy_hits {
                if !seen_ids.contains(&hit.1) {
                    seen_ids.push(hit.1);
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
            .map(|(score, idx)| snap.to_dto(idx, score))
            .collect();
        let entry_len = entries.len();

        SearchResponseDto {
            query: query.to_string(),
            entries,
            total_matches: total_matches.max(entry_len),
            indexed_count: total_entries,
            indexing: self.indexing.load(Ordering::Relaxed),
            build_mode: mode_to_str(self.build_mode.load(Ordering::Relaxed)).to_string(),
            duration_ms: started.elapsed().as_secs_f64() * 1000.0,
        }
    }
}

// ============================================================================
// Indexed Search Helpers (Prefix Tree + Flat CSR Galloping Intersection)
// ============================================================================

fn compact_top_k(buf: &mut Vec<(f64, usize)>, keep_cap: usize) {
    if buf.len() > keep_cap {
        buf.select_nth_unstable_by(keep_cap, |a, b| {
            b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1))
        });
        buf.truncate(keep_cap);
    }
}

fn search_filter_only(
    snap: &SearchIndexSnapshot,
    parsed: &ParsedQuery,
    allowed_ext_ids: &[u16],
    max_results: usize,
) -> (Vec<(f64, usize)>, usize) {
    let mut hits: Vec<(f64, usize)> = Vec::with_capacity(max_results * 2);
    if !allowed_ext_ids.is_empty() {
        let mut total = 0usize;
        for &eid in allowed_ext_ids {
            if let Some(postings) = snap.ext_index.get(eid as u32) {
                total = total.saturating_add(postings.len());
                for &id in postings.iter().take(max_results * 2) {
                    let e = &snap.entries[id as usize];
                    if !passes_filters(e, parsed, allowed_ext_ids) {
                        continue;
                    }
                    let d = snap.dir_of(e);
                    let score = 50.0 + 24.0 / (e.name.len() as f64 + 8.0) - (d.depth as f64) * 0.35;
                    hits.push((score, id as usize));
                }
            }
        }
        compact_top_k(&mut hits, max_results);
        return (hits, total);
    }

    let mut total = 0usize;
    let collect_cap = max_results * 4;
    for (idx, e) in snap.entries.iter().enumerate() {
        if passes_filters(e, parsed, allowed_ext_ids) {
            total += 1;
            if hits.len() < collect_cap {
                let d = snap.dir_of(e);
                let base = if e.is_dir { 55.0 } else { 50.0 };
                let score = base + 24.0 / (e.name.len() as f64 + 8.0) - (d.depth as f64) * 0.35;
                hits.push((score, idx));
            }
        }
    }
    compact_top_k(&mut hits, max_results);
    (hits, total)
}

fn search_phase1_filename_indexed(
    snap: &SearchIndexSnapshot,
    parsed: &ParsedQuery,
    allowed_ext_ids: &[u16],
    max_results: usize,
    keep_cap: usize,
    search_seq: &AtomicU64,
    my_seq: u64,
) -> (Vec<(f64, usize)>, usize, bool) {
    // 1. Collect all gram posting lists across all tokens
    let mut posting_slices: Vec<&[u32]> = Vec::new();
    let mut grams_buf: Vec<u32> = Vec::with_capacity(16);
    let mut has_any_gram = false;

    for token in &parsed.tokens {
        extract_grams_into(&token.text, &mut grams_buf);
        if !grams_buf.is_empty() {
            has_any_gram = true;
            for &g in &grams_buf {
                match snap.gram_index.get(g) {
                    Some(slice) if !slice.is_empty() => posting_slices.push(slice),
                    // Any missing gram guarantees 0 filename matches!
                    _ => return (Vec::new(), 0, false),
                }
            }
        }
    }

    // 2. If we have gram posting lists (all tokens >= 3 ASCII chars or any CJK char):
    //    Intersect rarest posting lists first via galloping search -> tiny candidate set!
    if has_any_gram {
        let mut ext_candidates: Option<Vec<u32>> = None;
        if !allowed_ext_ids.is_empty() {
            let ext_slices: Vec<&[u32]> = allowed_ext_ids
                .iter()
                .filter_map(|&eid| snap.ext_index.get(eid as u32))
                .collect();
            let u = union_sorted_slices(&ext_slices);
            if u.is_empty() {
                return (Vec::new(), 0, false);
            }
            ext_candidates = Some(u);
        }

        posting_slices.sort_unstable_by_key(|s| s.len());

        let candidates: Vec<u32> = if let Some(ext_vec) = ext_candidates {
            if ext_vec.len() < posting_slices[0].len() {
                let mut acc = ext_vec;
                for s in &posting_slices {
                    intersect_sorted_u32(&mut acc, s);
                    if acc.is_empty() {
                        return (Vec::new(), 0, false);
                    }
                }
                acc
            } else {
                let mut acc = posting_slices[0].to_vec();
                for s in &posting_slices[1..] {
                    intersect_sorted_u32(&mut acc, s);
                    if acc.is_empty() {
                        return (Vec::new(), 0, false);
                    }
                }
                intersect_sorted_u32(&mut acc, &ext_vec);
                acc
            }
        } else {
            let mut acc = posting_slices[0].to_vec();
            for s in &posting_slices[1..] {
                intersect_sorted_u32(&mut acc, s);
                if acc.is_empty() {
                    return (Vec::new(), 0, false);
                }
            }
            acc
        };

        // Score the narrowed candidate set
        let compact_trigger = keep_cap * 4;
        let mut hits: Vec<(f64, usize)> = Vec::with_capacity(keep_cap.min(256));
        let mut matched = 0usize;
        let mut cancelled = false;

        for (i, &id) in candidates.iter().enumerate() {
            if i & (SEARCH_CANCEL_STRIDE - 1) == 0 && search_seq.load(Ordering::Relaxed) != my_seq {
                cancelled = true;
                break;
            }
            let entry = &snap.entries[id as usize];
            if let Some(score) = score_entry_filename(snap, entry, parsed, allowed_ext_ids) {
                matched += 1;
                hits.push((score, id as usize));
                if hits.len() >= compact_trigger {
                    compact_top_k(&mut hits, keep_cap);
                }
            }
        }
        compact_top_k(&mut hits, keep_cap);
        return (hits, matched, cancelled);
    }

    // 3. Short ASCII tokens only (1 or 2 chars, e.g. "a", "rs", "py"):
    //    Use O(log N) Prefix Tree first!
    let mut hits: Vec<(f64, usize)> = Vec::with_capacity(keep_cap.min(256));
    let mut matched = 0usize;
    let mut cancelled = false;

    // Pick the longest short token for prefix tree lookup
    let best_token = parsed
        .tokens
        .iter()
        .max_by_key(|t| t.text.len())
        .map(|t| t.text.as_str())
        .unwrap_or("");

    let prefix_slice = snap.prefix_range(best_token);
    let compact_trigger = keep_cap * 4;
    let prefix_scan_cap = if parsed.tokens.len() == 1 && allowed_ext_ids.is_empty() {
        // Already sorted by prefix; cap huge 1-letter ranges like "a" at 65k so response stays < 3ms
        65_536usize
    } else {
        prefix_slice.len()
    };

    for (i, &id) in prefix_slice.iter().take(prefix_scan_cap).enumerate() {
        if i & (SEARCH_CANCEL_STRIDE - 1) == 0 && search_seq.load(Ordering::Relaxed) != my_seq {
            cancelled = true;
            break;
        }
        let entry = &snap.entries[id as usize];
        if let Some(score) = score_entry_filename(snap, entry, parsed, allowed_ext_ids) {
            matched += 1;
            hits.push((score, id as usize));
            if hits.len() >= compact_trigger {
                compact_top_k(&mut hits, keep_cap);
            }
        }
    }
    if prefix_slice.len() > prefix_scan_cap {
        matched = matched.max(prefix_slice.len());
    }
    compact_top_k(&mut hits, keep_cap);

    // If Prefix Tree already filled `max_results` (99% of 1-2 char queries), return in < 0.5ms!
    if cancelled || hits.len() >= max_results {
        return (hits, matched, cancelled);
    }

    // Rare 2-char substring not at filename start (e.g. "qx") -> fast bounded substring scan
    let existing: Vec<usize> = hits.iter().map(|&(_, idx)| idx).collect();
    let (sub_hits, sub_total, sub_cancelled) = run_parallel_entry_scan(
        &snap.entries,
        keep_cap,
        search_seq,
        my_seq,
        |entry| {
            if entry.name_lower.starts_with(best_token) {
                return None;
            }
            score_entry_filename(snap, entry, parsed, allowed_ext_ids)
        },
    );
    cancelled |= sub_cancelled;
    matched = matched.saturating_add(sub_total);
    for h in sub_hits {
        if !existing.contains(&h.1) {
            hits.push(h);
        }
    }
    compact_top_k(&mut hits, keep_cap);
    (hits, matched, cancelled)
}

/// Helper: intersect grams in a CSR index for a single substring. Returns `None` if no grams exist.
fn lookup_csr_for_text(csr: &FlatCsrIndex, text: &str) -> Option<Vec<u32>> {
    let mut grams = Vec::with_capacity(16);
    extract_grams_into(text, &mut grams);
    if grams.is_empty() {
        return None;
    }
    let mut slices: Vec<&[u32]> = Vec::with_capacity(grams.len());
    for &g in &grams {
        match csr.get(g) {
            Some(s) if !s.is_empty() => slices.push(s),
            _ => return Some(Vec::new()),
        }
    }
    slices.sort_unstable_by_key(|s| s.len());
    let mut acc = slices[0].to_vec();
    for s in &slices[1..] {
        intersect_sorted_u32(&mut acc, s);
        if acc.is_empty() {
            break;
        }
    }
    Some(acc)
}

/// Phase 2: Uses `dir_gram_index` + Directory Tree (`dir_entry_offsets`/`dir_entry_ids`)
/// + `gram_index` to answer `path:` / `a/b` queries AND mixed directory+filename queries
/// (e.g. `reports 2026`) in sub-millisecond time!
fn search_phase2_directory_tree(
    snap: &SearchIndexSnapshot,
    parsed: &ParsedQuery,
    allowed_ext_ids: &[u16],
    keep_cap: usize,
    search_seq: &AtomicU64,
    my_seq: u64,
) -> (Vec<(f64, usize)>, usize, bool) {
    if snap.dirs.is_empty() {
        return (Vec::new(), 0, false);
    }

    let has_path_token = parsed.tokens.iter().any(|t| t.match_path);
    let compact_trigger = keep_cap * 4;
    let mut hits: Vec<(f64, usize)> = Vec::with_capacity(keep_cap.min(256));
    let mut matched = 0usize;
    let mut cancelled = false;

    if has_path_token {
        // Intersect directory constraints across all explicit `match_path` tokens
        let mut dir_slices: Vec<&[u32]> = Vec::new();
        let mut grams_buf: Vec<u32> = Vec::with_capacity(16);
        let mut has_dir_gram = false;

        for token in &parsed.tokens {
            if !token.match_path {
                continue;
            }
            let dir_part = if let Some(slash_pos) = token.text.rfind('/') {
                &token.text[..slash_pos]
            } else {
                &token.text
            };
            extract_grams_into(dir_part, &mut grams_buf);
            if !grams_buf.is_empty() {
                has_dir_gram = true;
                for &g in &grams_buf {
                    match snap.dir_gram_index.get(g) {
                        Some(slice) if !slice.is_empty() => dir_slices.push(slice),
                        _ => return (Vec::new(), 0, false),
                    }
                }
            }
        }

        let candidate_dirs: Vec<u32> = if has_dir_gram {
            dir_slices.sort_unstable_by_key(|s| s.len());
            let mut acc = dir_slices[0].to_vec();
            for s in &dir_slices[1..] {
                intersect_sorted_u32(&mut acc, s);
                if acc.is_empty() {
                    return (Vec::new(), 0, false);
                }
            }
            acc
        } else {
            let mut dirs = Vec::new();
            for (did, d) in snap.dirs.iter().enumerate() {
                if did & 0x3FFF == 0 && search_seq.load(Ordering::Relaxed) != my_seq {
                    return (Vec::new(), 0, true);
                }
                let ok = parsed.tokens.iter().filter(|t| t.match_path).all(|t| {
                    let dir_part = if let Some(sp) = t.text.rfind('/') {
                        &t.text[..sp]
                    } else {
                        &t.text
                    };
                    dir_part.is_empty()
                        || find_bytes(d.path_lower.as_bytes(), dir_part.as_bytes()).is_some()
                });
                if ok {
                    dirs.push(did as u32);
                }
            }
            dirs
        };

        let mut visited = 0usize;
        'outer: for &did in &candidate_dirs {
            let dir_node = &snap.dirs[did as usize];
            for token in &parsed.tokens {
                if token.match_path {
                    if let Some(sp) = token.text.rfind('/') {
                        let dir_part = &token.text[..sp];
                        if !dir_part.is_empty()
                            && find_bytes(dir_node.path_lower.as_bytes(), dir_part.as_bytes())
                                .is_none()
                        {
                            continue 'outer;
                        }
                    }
                }
            }

            for &eid in snap.entries_in_dir(did) {
                visited += 1;
                if visited & (SEARCH_CANCEL_STRIDE - 1) == 0
                    && search_seq.load(Ordering::Relaxed) != my_seq
                {
                    cancelled = true;
                    break 'outer;
                }
                let entry = &snap.entries[eid as usize];
                if let Some(score) = score_entry_with_path(snap, entry, parsed, allowed_ext_ids) {
                    matched += 1;
                    hits.push((score, eid as usize));
                    if hits.len() >= compact_trigger {
                        compact_top_k(&mut hits, keep_cap);
                    }
                }
            }
        }

        compact_top_k(&mut hits, keep_cap);
        return (hits, matched, cancelled);
    }

    // Regular multi-token or single-token path fallback (e.g. `reports 2026` where `reports`
    // is in a directory name and `2026` is in the filename): pick the token with the smallest
    // total (matching dir children + matching filenames) candidate set!
    let mut best_candidates: Option<(Vec<u32>, Vec<u32>, usize)> = None; // (dir_ids, file_ids, est_cost)
    for token in &parsed.tokens {
        let dir_hits = lookup_csr_for_text(&snap.dir_gram_index, &token.text);
        let file_hits = lookup_csr_for_text(&snap.gram_index, &token.text);
        if let (Some(d_ids), Some(f_ids)) = (dir_hits, file_hits) {
            let dir_children_est: usize = d_ids
                .iter()
                .map(|&did| snap.entries_in_dir(did).len())
                .sum();
            let est = dir_children_est.saturating_add(f_ids.len());
            let replace = match &best_candidates {
                None => true,
                Some((_, _, best_est)) => est < *best_est,
            };
            if replace {
                best_candidates = Some((d_ids, f_ids, est));
            }
        }
    }

    let Some((cand_dirs, cand_files, _)) = best_candidates else {
        return (Vec::new(), 0, false);
    };

    let mut visited = 0usize;
    // 1. Check entries inside matching directories
    'dirs_loop: for &did in &cand_dirs {
        for &eid in snap.entries_in_dir(did) {
            visited += 1;
            if visited & (SEARCH_CANCEL_STRIDE - 1) == 0
                && search_seq.load(Ordering::Relaxed) != my_seq
            {
                cancelled = true;
                break 'dirs_loop;
            }
            let entry = &snap.entries[eid as usize];
            if let Some(score) = score_entry_with_path(snap, entry, parsed, allowed_ext_ids) {
                matched += 1;
                hits.push((score, eid as usize));
                if hits.len() >= compact_trigger {
                    compact_top_k(&mut hits, keep_cap);
                }
            }
        }
    }

    // 2. Check filename-matched candidates (for multi-token mixed dir+filename queries)
    if !cancelled && parsed.tokens.len() > 1 {
        for &eid in &cand_files {
            visited += 1;
            if visited & (SEARCH_CANCEL_STRIDE - 1) == 0
                && search_seq.load(Ordering::Relaxed) != my_seq
            {
                cancelled = true;
                break;
            }
            let entry = &snap.entries[eid as usize];
            if let Some(score) = score_entry_with_path(snap, entry, parsed, allowed_ext_ids) {
                matched += 1;
                hits.push((score, eid as usize));
                if hits.len() >= compact_trigger {
                    compact_top_k(&mut hits, keep_cap);
                }
            }
        }
    }

    compact_top_k(&mut hits, keep_cap);
    (hits, matched, cancelled)
}

/// Phase 3: Bounded filename-only fuzzy subsequence fallback.
fn search_phase3_fuzzy_fallback(
    snap: &SearchIndexSnapshot,
    parsed: &ParsedQuery,
    allowed_ext_ids: &[u16],
    keep_cap: usize,
    search_seq: &AtomicU64,
    my_seq: u64,
) -> (Vec<(f64, usize)>, usize) {
    let (hits, total, _) = run_parallel_entry_scan(
        &snap.entries,
        keep_cap,
        search_seq,
        my_seq,
        |entry| score_entry_name_fuzzy(snap, entry, parsed, allowed_ext_ids),
    );
    (hits, total)
}

fn run_parallel_entry_scan<F>(
    entries: &[IndexedEntry],
    keep_cap: usize,
    search_seq: &AtomicU64,
    my_seq: u64,
    scorer: F,
) -> (Vec<(f64, usize)>, usize, bool)
where
    F: Fn(&IndexedEntry) -> Option<f64> + Sync,
{
    let total = entries.len();
    let compact_trigger = keep_cap * 4;
    let worker_count = if total < 24_000 {
        1
    } else {
        thread::available_parallelism()
            .map(|n| n.get().clamp(2, 6))
            .unwrap_or(4)
    };

    if worker_count <= 1 {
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

    compact_top_k(&mut merged, keep_cap);
    (merged, total_matched, any_cancelled)
}

// ============================================================================
// Filesystem Workers (Full + Incremental Scan)
// ============================================================================

fn scan_directory_entries(
    dir: &Path,
    dir_str: &str,
    depth: usize,
    engine: &FileSearchEngine,
    my_gen: u64,
    local_subdirs: &mut Vec<(PathBuf, usize)>,
) -> Vec<RawWalkEntry> {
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

        children.push(RawWalkEntry {
            name,
            dir_path: dir_str.to_string(),
            is_dir,
            ext,
            size,
            modified_ms,
        });

        if is_dir && depth < MAX_SCAN_DEPTH {
            local_subdirs.push((path, depth + 1));
        }
    }

    children
}

fn full_worker_loop(
    engine: Arc<FileSearchEngine>,
    queue_state: Arc<(Mutex<(VecDeque<(PathBuf, usize)>, usize)>, Condvar)>,
    staged_entries: Arc<Mutex<Vec<RawWalkEntry>>>,
    staged_dir_mtimes: Arc<Mutex<HashMap<String, u64>>>,
    my_gen: u64,
) {
    let mut local_batch: Vec<RawWalkEntry> = Vec::with_capacity(FLUSH_BATCH_SIZE);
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
        let mtime = dir_mtime_ms(&dir);
        local_mtimes.push((dir_str.clone(), mtime));
        engine.scanned_dirs.fetch_add(1, Ordering::Relaxed);
        engine.changed_dirs.fetch_add(1, Ordering::Relaxed);

        let mut children =
            scan_directory_entries(&dir, &dir_str, depth, &engine, my_gen, &mut local_subdirs);
        local_batch.append(&mut children);

        if local_batch.len() >= FLUSH_BATCH_SIZE
            && !engine.flush_raw_batch(&staged_entries, &mut local_batch, my_gen)
        {
            local_subdirs.clear();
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

    let _ = engine.flush_raw_batch(&staged_entries, &mut local_batch, my_gen);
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
    prev_snap: Arc<SearchIndexSnapshot>,
    old_dir_map: Arc<HashMap<String, u32>>,
    new_entries: Arc<Mutex<Vec<RawWalkEntry>>>,
    new_dir_mtimes: Arc<Mutex<HashMap<String, u64>>>,
    my_gen: u64,
) {
    let mut local_batch: Vec<RawWalkEntry> = Vec::with_capacity(FLUSH_BATCH_SIZE);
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

        let old_dir_id_opt = old_dir_map.get(&dir_str).copied();
        let unchanged = cur_mtime != 0
            && old_dir_id_opt
                .map(|did| prev_snap.dirs[did as usize].mtime_ms == cur_mtime)
                .unwrap_or(false);

        if unchanged {
            let old_did = old_dir_id_opt.unwrap();
            engine.reused_dirs.fetch_add(1, Ordering::Relaxed);
            local_mtimes.push((dir_str.clone(), cur_mtime));

            for &eid in prev_snap.entries_in_dir(old_did) {
                let item = &prev_snap.entries[eid as usize];
                if item.is_dir && depth < MAX_SCAN_DEPTH {
                    let child_path = PathBuf::from(join_dir_and_name(&dir_str, &item.name));
                    if !should_skip_virtual_mount(&child_path) {
                        local_subdirs.push((child_path, depth + 1));
                    }
                }
                local_batch.push(RawWalkEntry {
                    name: item.name.clone(),
                    dir_path: dir_str.clone(),
                    is_dir: item.is_dir,
                    ext: prev_snap.ext_of(item).to_string(),
                    size: item.size,
                    modified_ms: item.modified_ms,
                });
            }
        } else {
            engine.changed_dirs.fetch_add(1, Ordering::Relaxed);
            local_mtimes.push((dir_str.clone(), cur_mtime));
            let fresh =
                scan_directory_entries(&dir, &dir_str, depth, &engine, my_gen, &mut local_subdirs);

            if let Some(old_did) = old_dir_id_opt {
                let old_children = prev_snap.entries_in_dir(old_did);
                let old_map: HashMap<&str, (bool, u64, u64)> = old_children
                    .iter()
                    .map(|&eid| {
                        let e = &prev_snap.entries[eid as usize];
                        (e.name.as_str(), (e.is_dir, e.size, e.modified_ms))
                    })
                    .collect();
                let mut seen_old = 0usize;
                let mut added = 0usize;
                let mut updated = 0usize;
                for item in &fresh {
                    match old_map.get(item.name.as_str()) {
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
            && !engine.flush_raw_batch(&new_entries, &mut local_batch, my_gen)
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

    let _ = engine.flush_raw_batch(&new_entries, &mut local_batch, my_gen);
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

// ============================================================================
// Query Parsing & Zero-Alloc Scoring
// ============================================================================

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

/// Checks if normalized full path `dir_lower + "/" + name_lower` contains `needle`
/// without allocating a full path String.
#[inline]
fn find_in_full_path_lower(dir_lower: &str, name_lower: &str, needle: &[u8]) -> Option<usize> {
    let db = dir_lower.as_bytes();
    let nb = name_lower.as_bytes();
    if let Some(pos) = find_bytes(db, needle) {
        return Some(pos);
    }
    if let Some(pos) = find_bytes(nb, needle) {
        return Some(db.len() + 1 + pos);
    }
    if needle.len() >= 2 && !db.is_empty() && !nb.is_empty() {
        let needs_slash = !db.ends_with(b"/");
        let left_take = db.len().min(needle.len().saturating_sub(1));
        let right_take = nb.len().min(needle.len().saturating_sub(1));
        let mut bridge = [0u8; 256];
        let total = left_take + usize::from(needs_slash) + right_take;
        if total <= bridge.len() {
            bridge[..left_take].copy_from_slice(&db[db.len() - left_take..]);
            let mut off = left_take;
            if needs_slash {
                bridge[off] = b'/';
                off += 1;
            }
            bridge[off..off + right_take].copy_from_slice(&nb[..right_take]);
            if let Some(rel) = find_bytes(&bridge[..total], needle) {
                return Some((db.len() - left_take) + rel);
            }
        } else {
            let mut v = Vec::with_capacity(total);
            v.extend_from_slice(&db[db.len() - left_take..]);
            if needs_slash {
                v.push(b'/');
            }
            v.extend_from_slice(&nb[..right_take]);
            if let Some(rel) = find_bytes(&v, needle) {
                return Some((db.len() - left_take) + rel);
            }
        }
    }
    None
}

#[inline]
fn passes_filters(entry: &IndexedEntry, query: &ParsedQuery, allowed_ext_ids: &[u16]) -> bool {
    if query.only_dirs && !entry.is_dir {
        return false;
    }
    if query.only_files && entry.is_dir {
        return false;
    }
    if !allowed_ext_ids.is_empty() && (entry.is_dir || !allowed_ext_ids.contains(&entry.ext_id)) {
        return false;
    }
    true
}

#[inline]
fn score_entry_filename(
    snap: &SearchIndexSnapshot,
    entry: &IndexedEntry,
    query: &ParsedQuery,
    allowed_ext_ids: &[u16],
) -> Option<f64> {
    if !passes_filters(entry, query, allowed_ext_ids) {
        return None;
    }
    let name_bytes = entry.name_lower.as_bytes();
    let mut total_score = 0.0;

    for token in &query.tokens {
        let needle = token.text.as_bytes();
        let token_score = if name_bytes == needle {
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
        } else {
            return None;
        };
        total_score += token_score;
    }

    let length_bonus = 24.0 / (entry.name.len() as f64 + 8.0);
    let depth_penalty = (snap.dir_of(entry).depth as f64) * 0.35;
    Some(total_score + length_bonus - depth_penalty)
}

#[inline]
fn score_entry_with_path(
    snap: &SearchIndexSnapshot,
    entry: &IndexedEntry,
    query: &ParsedQuery,
    allowed_ext_ids: &[u16],
) -> Option<f64> {
    if !passes_filters(entry, query, allowed_ext_ids) {
        return None;
    }
    let dir = snap.dir_of(entry);
    let name_bytes = entry.name_lower.as_bytes();
    let mut total_score = 0.0;

    for token in &query.tokens {
        let needle = token.text.as_bytes();
        let token_score = if token.match_path {
            let pos = find_in_full_path_lower(&dir.path_lower, &entry.name_lower, needle)?;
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
        } else {
            let pos = find_in_full_path_lower(&dir.path_lower, &entry.name_lower, needle)?;
            62.0 - (pos as f64).min(40.0) * 0.25
        };
        total_score += token_score;
    }

    let length_bonus = 24.0 / (entry.name.len() as f64 + 8.0);
    let depth_penalty = (dir.depth as f64) * 0.35;
    Some(total_score + length_bonus - depth_penalty)
}

#[inline]
fn score_entry_name_fuzzy(
    snap: &SearchIndexSnapshot,
    entry: &IndexedEntry,
    query: &ParsedQuery,
    allowed_ext_ids: &[u16],
) -> Option<f64> {
    if !passes_filters(entry, query, allowed_ext_ids) {
        return None;
    }
    let mut total_score = 0.0;
    for token in &query.tokens {
        let fuzzy = fuzzy_subsequence_score(&entry.name_lower, &token.text)?;
        total_score += 75.0 + fuzzy;
    }
    let length_bonus = 24.0 / (entry.name.len() as f64 + 8.0);
    let depth_penalty = (snap.dir_of(entry).depth as f64) * 0.35;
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

// ============================================================================
// Extension Entrypoints (`activate` / `deactivate`)
// ============================================================================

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
    eng.bootstrap(
        &context.extension_path,
        &context.global_storage_path,
        custom_roots,
        daily_auto,
    );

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
        "Rust file-search v1.0.1 activated (DirectoryTree + PrefixTree + Trigram/CJK InvertedIndex persisted in extension/index).",
    );

    Ok(json!({
        "providerId": "file-search.provider",
        "ready": true,
        "indexPath": eng.index_file_path().to_string_lossy()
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
