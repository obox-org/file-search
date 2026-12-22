//! Persistent directory blocks + lean filename-only SQLite trigram/prefix/extension inverted index.
//!
//! Key performance guarantees:
//! - `gram_chunks` indexes ONLY filenames (3-byte trigrams, 2-byte prefixes, extensions) — never
//!   parent directory paths — preventing 50k+ block explosions on common path segments like
//!   `Users`, `AppData`, `Program Files`, `Windows`, or `Documents`.
//! - Persistent read-only WAL connection with an 8 MB bounded page cache keeps hot B-tree pages
//!   resident across keystrokes with zero per-query connection setup overhead.
//! - Multi-stage query pipeline (filename index -> bounded parent-dir supplement -> bounded fuzzy
//!   fallback) with strict latency budgets and rapid `search_seq` cancellation every 16 blocks so
//!   even 1-character queries or typos on 2M+ files stay responsive (<5ms typical, <=90ms worst case).
use super::*;
use memchr::memmem::Finder;
use rusqlite::{params, Connection, OpenFlags, OptionalExtension};
use std::collections::{HashMap, HashSet};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const BLOCK: usize = 64 * 1024;
const GRAM_FLUSH_POSTINGS: usize = 250_000;
const PREFIX2_GRAM_TAG: i64 = 1i64 << 28;
const EXT_GRAM_TAG: i64 = 1i64 << 30;
const EXACT_SOFT_BUDGET_MS: u128 = 25;
const EXACT_MED_BUDGET_MS: u128 = 50;
const EXACT_HARD_BUDGET_MS: u128 = 90;
const FUZZY_BUDGET_MS: u128 = 60;
const MIN_BLOCKS_BEFORE_BUDGET: usize = 256;
pub(super) const GRAM_VERSION: u32 = 2;
pub(super) const DB: &str = "file-search-v3.sqlite";

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Summary {
    #[serde(default)]
    pub dirs: usize,
    #[serde(default)]
    pub grams: usize,
    #[serde(default)]
    pub gram_version: u32,
    pub count: usize,
    pub roots: Vec<String>,
    pub full: u64,
    pub last: u64,
    pub mode: u8,
    pub elapsed: f64,
    pub added: usize,
    pub updated: usize,
    pub removed: usize,
}

fn dir_lower_and_depth(dir: &str) -> (String, u16) {
    let (mut path, mut depth) = normalize_path_lower_and_depth(dir);
    if !path.ends_with('/') && !path.is_empty() {
        path.push('/');
        depth = depth.saturating_add(1);
    }
    (path, depth)
}

#[inline]
fn ext_gram(ext: &str) -> i64 {
    let mut h: u32 = 2166136261;
    for &b in ext.as_bytes() {
        h ^= b as u32;
        h = h.wrapping_mul(16777619);
    }
    EXT_GRAM_TAG | ((h & 0x3FFF_FFFF) as i64)
}

#[inline]
fn prefix2_gram(b0: u8, b1: u8) -> i64 {
    PREFIX2_GRAM_TAG | ((b0 as i64) << 8) | (b1 as i64)
}

#[inline]
fn push_trigrams(bytes: &[u8], out: &mut Vec<i64>) {
    if bytes.len() < 3 {
        return;
    }
    for w in bytes.windows(3) {
        let g = ((w[0] as i64) << 16) | ((w[1] as i64) << 8) | (w[2] as i64);
        out.push(g);
    }
}

fn encode_varints(ids: &[i64], out: &mut Vec<u8>) {
    out.clear();
    let mut prev = 0u64;
    for &id in ids {
        let cur = id.max(0) as u64;
        let mut delta = cur.saturating_sub(prev);
        prev = cur;
        loop {
            let mut byte = (delta & 0x7F) as u8;
            delta >>= 7;
            if delta != 0 {
                byte |= 0x80;
            }
            out.push(byte);
            if delta == 0 {
                break;
            }
        }
    }
}

fn decode_varints_into(bytes: &[u8], out: &mut Vec<i64>) {
    let mut prev = 0u64;
    let mut i = 0;
    while i < bytes.len() {
        let mut delta = 0u64;
        let mut shift = 0u32;
        while i < bytes.len() {
            let b = bytes[i];
            i += 1;
            delta |= ((b & 0x7F) as u64) << shift;
            if (b & 0x80) == 0 {
                break;
            }
            shift = shift.saturating_add(7);
        }
        prev = prev.saturating_add(delta);
        out.push(prev as i64);
    }
}

struct GramFlusher {
    map: HashMap<i64, Vec<i64>>,
    postings: usize,
    scratch: Vec<i64>,
    enc_buf: Vec<u8>,
}

impl GramFlusher {
    fn new() -> Self {
        Self {
            map: HashMap::new(),
            postings: 0,
            scratch: Vec::with_capacity(256),
            enc_buf: Vec::with_capacity(256),
        }
    }

    /// Indexes ONLY filename trigrams, 2-byte filename prefixes, and extensions (never dir paths).
    fn add_block(&mut self, db: &Connection, block_id: i64, block_bytes: &[u8]) -> Result<()> {
        self.scratch.clear();
        let mut cursor = block_bytes;
        while !cursor.is_empty() {
            let item = next(&mut cursor)?;
            let nb = item.lower.as_bytes();
            if nb.len() >= 2 {
                self.scratch.push(prefix2_gram(nb[0], nb[1]));
            }
            push_trigrams(nb, &mut self.scratch);
            if cfg!(unix) && item.lower.contains('\\') {
                let norm = item.lower.replace('\\', "/");
                push_trigrams(norm.as_bytes(), &mut self.scratch);
            }
            if !item.is_dir {
                if let Some((stem, ext)) = item.lower.rsplit_once('.') {
                    if !stem.is_empty() && !ext.is_empty() {
                        self.scratch.push(ext_gram(ext));
                    }
                }
            }
        }
        self.scratch.sort_unstable();
        self.scratch.dedup();
        for &g in &self.scratch {
            self.map.entry(g).or_default().push(block_id);
        }
        self.postings += self.scratch.len();
        if self.postings >= GRAM_FLUSH_POSTINGS {
            self.flush(db)?;
        }
        Ok(())
    }

    fn flush(&mut self, db: &Connection) -> Result<()> {
        if self.map.is_empty() {
            return Ok(());
        }
        let mut stmt = db.prepare_cached("INSERT INTO gram_chunks(gram,ids) VALUES(?,?)")?;
        for (gram, mut ids) in self.map.drain() {
            ids.sort_unstable();
            ids.dedup();
            encode_varints(&ids, &mut self.enc_buf);
            stmt.execute(params![gram, &*self.enc_buf])?;
        }
        self.postings = 0;
        Ok(())
    }
}

fn open(engine: &FileSearchEngine, write: bool) -> Result<Connection> {
    let dir = engine.storage_dir.read().unwrap().clone();
    let db = if write {
        fs::create_dir_all(&dir)?;
        Connection::open(dir.join(DB))?
    } else {
        Connection::open_with_flags(dir.join(DB), OpenFlags::SQLITE_OPEN_READ_ONLY)?
    };
    db.busy_timeout(Duration::from_secs(5))?;
    if write {
        db.execute_batch(
            "PRAGMA mmap_size=0; PRAGMA cache_size=-4096; PRAGMA temp_store=MEMORY; PRAGMA journal_mode=WAL; PRAGMA synchronous=NORMAL; PRAGMA journal_size_limit=4194304;
            CREATE TABLE IF NOT EXISTS summary(id INTEGER PRIMARY KEY, data TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS dirs(id INTEGER PRIMARY KEY, path TEXT UNIQUE, stamp INTEGER, n INTEGER DEFAULT 0, lower_path TEXT NOT NULL DEFAULT '', depth INTEGER NOT NULL DEFAULT 0);
            CREATE TABLE IF NOT EXISTS blocks(dir INTEGER, data BLOB);
            CREATE INDEX IF NOT EXISTS by_dir ON blocks(dir);
            CREATE TABLE IF NOT EXISTS gram_chunks(gram INTEGER NOT NULL, ids BLOB NOT NULL);
            CREATE INDEX IF NOT EXISTS idx_gram_chunks ON gram_chunks(gram);",
        )?;
        let _ = db.execute("ALTER TABLE dirs ADD COLUMN lower_path TEXT NOT NULL DEFAULT ''", []);
        let _ = db.execute("ALTER TABLE dirs ADD COLUMN depth INTEGER NOT NULL DEFAULT 0", []);
    } else {
        db.execute_batch(
            "PRAGMA mmap_size=0; PRAGMA cache_size=-8192; PRAGMA temp_store=MEMORY; PRAGMA query_only=ON;",
        )?;
    }
    Ok(db)
}

#[cfg(target_os = "windows")]
fn trim_process_memory_after_scan() {
    use std::ffi::c_void;
    extern "system" {
        fn GetCurrentProcess() -> *mut c_void;
        fn GetProcessHeap() -> *mut c_void;
        fn HeapCompact(h_heap: *mut c_void, dw_flags: u32) -> usize;
        fn SetProcessWorkingSetSize(
            h_process: *mut c_void,
            dw_minimum_working_set_size: usize,
            dw_maximum_working_set_size: usize,
        ) -> i32;
    }
    unsafe {
        let heap = GetProcessHeap();
        if !heap.is_null() {
            let _ = HeapCompact(heap, 0);
        }
        let _ = SetProcessWorkingSetSize(GetCurrentProcess(), usize::MAX, usize::MAX);
    }
}

#[cfg(not(target_os = "windows"))]
fn trim_process_memory_after_scan() {}

fn save(db: &Connection, s: &mut Summary) -> Result<()> {
    s.dirs = db.query_row("SELECT count(*) FROM dirs", [], |r| r.get(0))?;
    s.grams = db.query_row("SELECT count(DISTINCT gram) FROM gram_chunks", [], |r| r.get(0))?;
    s.gram_version = GRAM_VERSION;
    db.execute(
        "INSERT OR REPLACE INTO summary VALUES(1,?)",
        [serde_json::to_string(s)?],
    )?;
    Ok(())
}

fn check(engine: &FileSearchEngine, gen: u64) -> Result<()> {
    if engine.generation.load(Ordering::Relaxed) != gen || engine.stopping.load(Ordering::Relaxed) {
        return Err("indexing cancelled".into());
    }
    Ok(())
}

fn append(buf: &mut Vec<u8>, name: &str, is_dir: bool, size: u64, mtime: u64) -> Result<()> {
    let lower = to_lowercase_fast(name);
    let folded = if lower == name { "" } else { &lower };
    buf.extend(u16::try_from(name.len())?.to_le_bytes());
    buf.extend(u16::try_from(folded.len())?.to_le_bytes());
    buf.push(is_dir as u8);
    buf.extend(size.to_le_bytes());
    buf.extend(mtime.to_le_bytes());
    buf.extend(name.as_bytes());
    buf.extend(folded.as_bytes());
    Ok(())
}

struct Item<'a> {
    name: &'a str,
    lower: &'a str,
    is_dir: bool,
    size: u64,
    mtime: u64,
}

#[inline]
fn next<'a>(buf: &mut &'a [u8]) -> Result<Item<'a>> {
    let (h, tail) = buf.split_at_checked(21).ok_or("short index record")?;
    let len = u16::from_le_bytes([h[0], h[1]]) as usize;
    let folded = u16::from_le_bytes([h[2], h[3]]) as usize;
    let (raw, tail) = tail
        .split_at_checked(len + folded)
        .ok_or("short index name")?;
    *buf = tail;
    let name = std::str::from_utf8(&raw[..len])?;
    let lower = if folded == 0 {
        name
    } else {
        std::str::from_utf8(&raw[len..])?
    };
    Ok(Item {
        name,
        lower,
        is_dir: h[4] != 0,
        size: u64::from_le_bytes(h[5..13].try_into()?),
        mtime: u64::from_le_bytes(h[13..21].try_into()?),
    })
}

fn flush(
    db: &Connection,
    dir: i64,
    buf: &mut Vec<u8>,
    n: usize,
    grams: &mut GramFlusher,
) -> Result<()> {
    if !buf.is_empty() {
        db.prepare_cached("INSERT INTO blocks(dir,data) VALUES(?,?)")?
            .execute(params![dir, &*buf])?;
        let block_id = db.last_insert_rowid();
        db.prepare_cached("UPDATE dirs SET n=n+? WHERE id=?")?
            .execute(params![n, dir])?;
        grams.add_block(db, block_id, buf)?;
        buf.clear();
    }
    Ok(())
}

fn rebuild_grams_from_blocks(
    db: &mut Connection,
    e: &FileSearchEngine,
    gen: u64,
    summary: &mut Summary,
) -> Result<()> {
    // Allow immediate searches against existing blocks while upgrading gram_chunks
    if summary.count > 0 {
        e.indexed_count.store(summary.count, Ordering::Release);
    }
    let tx = db.transaction()?;
    {
        let mut missing_stmt =
            tx.prepare("SELECT id, path FROM dirs WHERE lower_path = '' AND path != ''")?;
        let missing: Vec<(i64, String)> = missing_stmt
            .query_map([], |r| Ok((r.get::<_, i64>(0)?, r.get::<_, String>(1)?)))?
            .collect::<std::result::Result<Vec<_>, _>>()?;
        drop(missing_stmt);
        let mut upd = tx.prepare("UPDATE dirs SET lower_path=?, depth=? WHERE id=?")?;
        for (idx, (id, path)) in missing.into_iter().enumerate() {
            if idx % 2048 == 0 {
                check(e, gen)?;
            }
            let (lower, depth) = dir_lower_and_depth(&path);
            upd.execute(params![lower, depth as i64, id])?;
        }
    }

    tx.execute("DELETE FROM gram_chunks", [])?;
    let mut grams = GramFlusher::new();
    {
        let mut stmt = tx.prepare("SELECT rowid, data FROM blocks ORDER BY rowid")?;
        let mut rows = stmt.query([])?;
        let mut seen = 0usize;
        while let Some(row) = rows.next()? {
            if seen % 1024 == 0 {
                check(e, gen)?;
            }
            seen += 1;
            let block_id: i64 = row.get(0)?;
            let bytes = row.get_ref(1)?.as_blob()?;
            grams.add_block(&tx, block_id, bytes)?;
        }
    }
    grams.flush(&tx)?;
    save(&tx, summary)?;
    tx.commit()?;
    let _ = db.execute_batch("PRAGMA wal_checkpoint(TRUNCATE); PRAGMA shrink_memory;");
    Ok(())
}

pub(super) fn load(e: &FileSearchEngine, gen: u64) -> Result<Option<Summary>> {
    let mut db = open(e, true)?;
    if let Some(raw) = db
        .query_row("SELECT data FROM summary WHERE id=1", [], |r| {
            r.get::<_, String>(0)
        })
        .optional()?
    {
        let mut summary: Summary = serde_json::from_str(&raw)?;
        if summary.gram_version < GRAM_VERSION {
            rebuild_grams_from_blocks(&mut db, e, gen, &mut summary)?;
        } else {
            let _ = db.execute_batch("PRAGMA shrink_memory;");
        }
        return Ok(Some(summary));
    }
    let legacy = e.cache_file_path();
    if !legacy.exists() {
        return Ok(None);
    }
    let tx = db.transaction()?;
    tx.execute_batch("DELETE FROM gram_chunks; DELETE FROM blocks; DELETE FROM dirs;")?;
    let mut r = BufReader::with_capacity(512 * 1024, File::open(legacy)?);
    let mut magic = [0; 8];
    r.read_exact(&mut magic)?;
    let version = read_u32(&mut r)?;
    let v1 = &magic == INDEX_MAGIC_V1 && version == INDEX_FORMAT_VERSION_V1;
    let v3 = &magic == b"OBOXIDX3" && version == 3;
    if !v3 && !v1 && !(&magic == INDEX_MAGIC_V2 && version == INDEX_FORMAT_VERSION_V2) {
        return Err("invalid legacy cache".into());
    }
    let mut s = Summary {
        full: read_u64(&mut r)?,
        last: read_u64(&mut r)?,
        mode: read_u8(&mut r)?,
        elapsed: read_f64(&mut r)?,
        added: read_u64(&mut r)? as usize,
        updated: read_u64(&mut r)? as usize,
        removed: read_u64(&mut r)? as usize,
        ..Default::default()
    };
    let roots = read_u32(&mut r)?;
    if roots > 4096 {
        return Err("invalid root count".into());
    }
    for _ in 0..roots {
        s.roots.push(read_str(&mut r)?)
    }
    if v3 {
        let extensions = read_u32(&mut r)?;
        if extensions > 65536 {
            return Err("invalid extension table".into());
        }
        let mut skip = Vec::new();
        for _ in 0..extensions {
            skip_str(&mut r, &mut skip)?;
        }
    }
    let dirs = read_u32(&mut r)? as usize;
    if dirs > MAX_INDEX_ENTRIES {
        return Err("invalid directory count".into());
    }
    for i in 0..dirs {
        check(e, gen)?;
        let path = read_str(&mut r)?;
        if v3 {
            read_u32(&mut r)?;
        }
        let stamp = read_u64(&mut r)?;
        let (lower, depth) = dir_lower_and_depth(&path);
        tx.prepare_cached("INSERT INTO dirs(id,path,stamp,lower_path,depth) VALUES(?,?,?,?,?)")?
            .execute(params![i + 1, path, stamp, &lower, depth as i64])?;
    }
    s.count = read_u32(&mut r)? as usize;
    if s.count > MAX_INDEX_ENTRIES {
        return Err("invalid entry count".into());
    }
    let mut skip = Vec::new();
    let mut buf = Vec::with_capacity(BLOCK);
    let mut grams = GramFlusher::new();
    let mut current = String::new();
    let (mut id, mut n) = (0, 0);
    for i in 0..s.count {
        if i % 4096 == 0 {
            check(e, gen)?;
            e.scanned_count.store(i, Ordering::Relaxed);
        }
        if v3 {
            let name = read_str(&mut r)?;
            let dir = read_u32(&mut r)? as usize;
            if dir >= dirs {
                return Err("invalid directory reference".into());
            }
            r.read_exact(&mut [0; 2])?;
            let next_id = (dir + 1) as i64;
            if id != next_id || buf.len() >= BLOCK {
                flush(&tx, id, &mut buf, n, &mut grams)?;
                n = 0;
                id = next_id;
            }
            append(
                &mut buf,
                &name,
                read_u8(&mut r)? != 0,
                read_u64(&mut r)?,
                read_u64(&mut r)?,
            )?;
            n += 1;
            continue;
        }
        skip_str(&mut r, &mut skip)?;
        let path = read_str(&mut r)?;
        if v1 {
            skip_str(&mut r, &mut skip)?
        }
        let is_dir = read_u8(&mut r)? != 0;
        skip_str(&mut r, &mut skip)?;
        let path = Path::new(&path);
        let parent = path
            .parent()
            .and_then(Path::to_str)
            .ok_or("missing directory")?;
        let name = path
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or("missing name")?;
        if id == 0 || current != parent || buf.len() >= BLOCK {
            flush(&tx, id, &mut buf, n, &mut grams)?;
            n = 0;
            if id == 0 || current != parent {
                let (lower, depth) = dir_lower_and_depth(parent);
                tx.prepare_cached(
                    "INSERT OR IGNORE INTO dirs(path,stamp,lower_path,depth) VALUES(?,0,?,?)",
                )?
                .execute(params![parent, &lower, depth as i64])?;
                id = tx
                    .prepare_cached("SELECT id FROM dirs WHERE path=?")?
                    .query_row([parent], |r| r.get(0))?;
                current = parent.to_owned();
            }
        }
        append(&mut buf, name, is_dir, read_u64(&mut r)?, read_u64(&mut r)?)?;
        n += 1;
    }
    flush(&tx, id, &mut buf, n, &mut grams)?;
    grams.flush(&tx)?;
    check(e, gen)?;
    save(&tx, &mut s)?;
    tx.commit()?;
    let _ = db.execute_batch("PRAGMA wal_checkpoint(TRUNCATE); PRAGMA shrink_memory;");
    drop(db);
    trim_process_memory_after_scan();
    Ok(Some(s))
}

pub(super) fn scan(
    e: &FileSearchEngine,
    roots: Vec<PathBuf>,
    gen: u64,
    mode: u8,
) -> Result<Summary> {
    let start = Instant::now();
    let mut db = open(e, true)?;
    let tx = db.transaction()?;
    let mut s = Summary {
        roots: roots
            .iter()
            .map(|p| p.to_string_lossy().into_owned())
            .collect(),
        mode,
        ..Default::default()
    };
    let incremental = mode == MODE_INCREMENTAL;
    tx.execute_batch(
        "CREATE TEMP TABLE queue(id INTEGER PRIMARY KEY AUTOINCREMENT, path TEXT UNIQUE, depth INTEGER);
        CREATE TEMP TABLE previous(name TEXT PRIMARY KEY, is_dir INTEGER, size INTEGER, mtime INTEGER) WITHOUT ROWID;",
    )?;
    if !incremental {
        tx.execute_batch(
            "DELETE FROM gram_chunks; DELETE FROM blocks; DELETE FROM dirs; DELETE FROM summary;",
        )?;
        e.gram_ready.store(false, Ordering::Release);
    }
    for root in &s.roots {
        tx.execute(
            "INSERT OR IGNORE INTO queue(path,depth) VALUES(?,0)",
            [root],
        )?;
    }
    let first = !incremental && !e.has_full_index.load(Ordering::Relaxed);
    let mut published = 0;
    let mut last_publish = Instant::now();
    let mut cursor = 0i64;
    let mut buf = Vec::with_capacity(BLOCK);
    let mut grams = GramFlusher::new();
    let storage = e.storage_dir.read().unwrap().clone();
    while let Some((row, path, depth)) = tx
        .prepare_cached("SELECT rowid,path,depth FROM queue WHERE rowid>? ORDER BY rowid LIMIT 1")?
        .query_row([cursor], |r| {
            Ok((
                r.get::<_, i64>(0)?,
                r.get::<_, String>(1)?,
                r.get::<_, usize>(2)?,
            ))
        })
        .optional()?
    {
        check(e, gen)?;
        cursor = row;
        let dir = Path::new(&path);
        if dir.symlink_metadata().map_or(true, |m| !m.is_dir()) {
            tx.execute("DELETE FROM queue WHERE rowid=?", [row])?;
            continue;
        }
        let stamp = dir_mtime_ms(dir);
        e.scanned_dirs.fetch_add(1, Ordering::Relaxed);
        let (id, old_stamp, old_n) = tx
            .prepare_cached("SELECT id,stamp,n FROM dirs WHERE path=?")?
            .query_row([&path], |r| {
                Ok((
                    r.get::<_, i64>(0)?,
                    r.get::<_, u64>(1)?,
                    r.get::<_, usize>(2)?,
                ))
            })
            .optional()?
            .unwrap_or_default();
        let reuse = incremental && stamp != 0 && stamp == old_stamp && id != 0;
        let mut enqueue =
            tx.prepare_cached("INSERT OR IGNORE INTO queue(path,depth) VALUES(?,?)")?;
        if id != 0 {
            let mut blocks = tx.prepare_cached("SELECT data FROM blocks WHERE dir=?")?;
            let mut rows = blocks.query([id])?;
            let mut remember =
                tx.prepare_cached("INSERT OR REPLACE INTO previous VALUES(?,?,?,?)")?;
            while let Some(block) = rows.next()? {
                check(e, gen)?;
                let mut bytes = block.get_ref(0)?.as_blob()?;
                while !bytes.is_empty() {
                    let item = next(&mut bytes)?;
                    if !reuse {
                        remember.execute(params![
                            item.name,
                            item.is_dir,
                            item.size as i64,
                            item.mtime as i64
                        ])?;
                    } else if item.is_dir
                        && depth < MAX_SCAN_DEPTH
                        && Path::new(item.name).file_name() == Some(item.name.as_ref())
                    {
                        enqueue
                            .execute(params![dir.join(item.name).to_string_lossy(), depth + 1])?;
                    }
                }
            }
        }
        if reuse {
            s.count += old_n;
            e.reused_dirs.fetch_add(1, Ordering::Relaxed);
        } else {
            e.changed_dirs.fetch_add(1, Ordering::Relaxed);
            if id != 0 {
                tx.prepare_cached("DELETE FROM blocks WHERE dir=?")?
                    .execute([id])?;
            }
            let (dir_lower, dir_depth) = dir_lower_and_depth(&path);
            let id: i64 = tx
                .prepare_cached(
                    "INSERT INTO dirs(path,stamp,lower_path,depth) VALUES(?,?,?,?)
                 ON CONFLICT(path) DO UPDATE SET stamp=excluded.stamp,n=0,lower_path=excluded.lower_path,depth=excluded.depth RETURNING id",
                )?
                .query_row(params![&path, stamp, &dir_lower, dir_depth as i64], |r| r.get(0))?;
            let mut n = 0;
            let mut previous =
                tx.prepare_cached("DELETE FROM previous WHERE name=? RETURNING is_dir,size,mtime")?;
            match fs::read_dir(dir) {
                Ok(files) => {
                    for entry in files.flatten() {
                        check(e, gen)?;
                        let Ok(ft) = entry.file_type() else { continue };
                        if ft.is_symlink() {
                            continue;
                        }
                        let p = entry.path();
                        if should_skip_virtual_mount(&p) || p == storage {
                            continue;
                        }
                        let Ok(meta) = entry.metadata() else { continue };
                        let is_dir = ft.is_dir();
                        let size = if is_dir { 0 } else { meta.len() };
                        let mtime = meta
                            .modified()
                            .ok()
                            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                            .map_or(0, |d| d.as_millis() as u64);
                        let name = entry.file_name().to_string_lossy().into_owned();
                        if is_dir && depth < MAX_SCAN_DEPTH {
                            enqueue.execute(params![p.to_string_lossy(), depth + 1])?;
                        }
                        if incremental && old_n > 0 {
                            let prev = previous
                                .query_row([&name], |r| {
                                    Ok((
                                        r.get::<_, bool>(0)?,
                                        r.get::<_, i64>(1)?,
                                        r.get::<_, i64>(2)?,
                                    ))
                                })
                                .optional()?;
                            match prev {
                                None => s.added += 1,
                                Some(old) if old != (is_dir, size as i64, mtime as i64) => {
                                    s.updated += 1;
                                }
                                _ => {}
                            }
                        } else {
                            s.added += 1
                        }
                        append(&mut buf, &name, is_dir, size, mtime)?;
                        n += 1;
                        s.count += 1;
                        if buf.len() >= BLOCK {
                            flush(&tx, id, &mut buf, n, &mut grams)?;
                            n = 0;
                            e.scanned_count.store(s.count, Ordering::Relaxed);
                        }
                        if s.count > MAX_INDEX_ENTRIES {
                            return Err("File index limit reached. Narrow the search roots.".into());
                        }
                    }
                }
                Err(_) => {
                    tx.execute("UPDATE dirs SET stamp=0 WHERE id=?", [id])?;
                }
            }
            flush(&tx, id, &mut buf, n, &mut grams)?;
            if old_n > 0 {
                s.removed += tx.execute("DELETE FROM previous", [])?;
            }
        }
        if s.count > MAX_INDEX_ENTRIES {
            return Err("File index limit reached. Narrow the search roots.".into());
        }
        e.scanned_count.store(s.count, Ordering::Relaxed);
        if first
            && s.count > published
            && (s.count - published >= 65_536 || last_publish.elapsed() >= Duration::from_secs(2))
        {
            check(e, gen)?;
            grams.flush(&tx)?;
            tx.execute_batch("COMMIT; BEGIN IMMEDIATE;")?;
            e.gram_ready.store(true, Ordering::Release);
            e.indexed_count.store(s.count, Ordering::Release);
            published = s.count;
            last_publish = Instant::now();
        }
    }
    if incremental {
        s.removed += tx.query_row(
            "SELECT coalesce(sum(n),0) FROM dirs WHERE path NOT IN (SELECT path FROM queue)",
            [],
            |r| r.get::<_, usize>(0),
        )?;
        tx.execute_batch(
            "DELETE FROM blocks WHERE dir IN (SELECT id FROM dirs WHERE path NOT IN (SELECT path FROM queue));
            DELETE FROM dirs WHERE path NOT IN (SELECT path FROM queue);",
        )?;
    }
    grams.flush(&tx)?;
    check(e, gen)?;
    s.elapsed = start.elapsed().as_secs_f64() * 1000.;
    s.last = now_epoch_ms();
    s.full = if incremental {
        e.last_full_build_at.load(Ordering::Relaxed)
    } else {
        s.last
    };
    save(&tx, &mut s)?;
    tx.commit()?;
    let _ = db.execute_batch("PRAGMA wal_checkpoint(TRUNCATE); PRAGMA shrink_memory;");
    drop(db);
    trim_process_memory_after_scan();
    Ok(s)
}

struct Hit(SearchEntryDto, usize);
impl PartialEq for Hit {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for Hit {}
impl PartialOrd for Hit {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Hit {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        other
            .0
            .score
            .total_cmp(&self.0.score)
            .then(self.1.cmp(&other.1))
    }
}

fn load_gram_blocks(db: &Connection, gram: i64) -> Result<Vec<i64>> {
    let mut stmt = db.prepare_cached("SELECT ids FROM gram_chunks WHERE gram=?")?;
    let mut rows = stmt.query([gram])?;
    let mut out = Vec::new();
    let mut chunks = 0usize;
    let mut needs_sort = false;
    while let Some(row) = rows.next()? {
        let blob = row.get_ref(0)?.as_blob()?;
        let prev_len = out.len();
        decode_varints_into(blob, &mut out);
        if chunks > 0 && prev_len > 0 && out.len() > prev_len && out[prev_len] <= out[prev_len - 1]
        {
            needs_sort = true;
        }
        chunks += 1;
    }
    if needs_sort {
        out.sort_unstable();
        out.dedup();
    } else if chunks > 1 {
        out.dedup();
    }
    Ok(out)
}

fn intersect_sorted(a: &[i64], b: &[i64]) -> Vec<i64> {
    let (small, big) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    let mut out = Vec::with_capacity(small.len().min(256));
    if small.is_empty() || big.is_empty() {
        return out;
    }
    if big.len() > small.len().saturating_mul(8) {
        let mut lo = 0usize;
        for &val in small {
            if lo >= big.len() {
                break;
            }
            match big[lo..].binary_search(&val) {
                Ok(pos) => {
                    out.push(val);
                    lo += pos + 1;
                }
                Err(pos) => {
                    lo += pos;
                }
            }
        }
        return out;
    }
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                out.push(a[i]);
                i += 1;
                j += 1;
            }
        }
    }
    out
}

fn union_sorted(mut a: Vec<i64>, b: Vec<i64>) -> Vec<i64> {
    if a.is_empty() {
        return b;
    }
    if b.is_empty() {
        return a;
    }
    a.extend(b);
    a.sort_unstable();
    a.dedup();
    a
}

fn sample_trigrams(bytes: &[u8], out: &mut Vec<i64>) {
    if bytes.len() < 3 {
        return;
    }
    let total = bytes.len() - 2;
    if total <= 6 {
        for w in bytes.windows(3) {
            out.push(((w[0] as i64) << 16) | ((w[1] as i64) << 8) | (w[2] as i64));
        }
    } else {
        for k in 0..6 {
            let idx = k * (total - 1) / 5;
            let w = &bytes[idx..idx + 3];
            out.push(((w[0] as i64) << 16) | ((w[1] as i64) << 8) | (w[2] as i64));
        }
    }
}

fn resolve_ext_candidates(db: &Connection, exts: &[String]) -> Result<Option<Vec<i64>>> {
    if exts.is_empty() {
        return Ok(None);
    }
    if exts.len() == 1 {
        return Ok(Some(load_gram_blocks(db, ext_gram(&exts[0]))?));
    }
    let mut union = Vec::new();
    for ext in exts {
        union.extend(load_gram_blocks(db, ext_gram(ext))?);
    }
    union.sort_unstable();
    union.dedup();
    Ok(Some(union))
}

fn find_blocks_by_dir_substr(db: &Connection, needle: &str, max_dirs: i64) -> Result<Vec<i64>> {
    let mut stmt = db.prepare_cached(
        "SELECT b.rowid FROM dirs d JOIN blocks b ON b.dir=d.id WHERE instr(d.lower_path, ?) > 0 LIMIT ?",
    )?;
    let mut rows = stmt.query(params![needle, max_dirs])?;
    let mut out = Vec::new();
    while let Some(row) = rows.next()? {
        out.push(row.get::<_, i64>(0)?);
    }
    out.sort_unstable();
    out.dedup();
    Ok(out)
}

fn intersect_grams(db: &Connection, grams: &[i64], ext_list: Option<Vec<i64>>) -> Result<Vec<i64>> {
    let mut lists: Vec<Vec<i64>> = Vec::with_capacity(grams.len() + 1);
    for &g in grams {
        let list = load_gram_blocks(db, g)?;
        if list.is_empty() {
            return Ok(Vec::new());
        }
        lists.push(list);
    }
    if let Some(el) = ext_list {
        if el.is_empty() {
            return Ok(Vec::new());
        }
        lists.push(el);
    }
    if lists.is_empty() {
        return Ok(Vec::new());
    }
    lists.sort_by_key(|v| v.len());
    let mut acc = lists.remove(0);
    for next_list in lists {
        acc = intersect_sorted(&acc, &next_list);
        if acc.is_empty() {
            break;
        }
    }
    Ok(acc)
}

/// Resolves fast candidate blocks using ONLY filename grams (+ `dirs` table for `path:` tokens).
/// Returns `(candidates, prefix2_only)` where `prefix2_only` indicates a 2-byte prefix fast-path.
fn resolve_primary_candidates(
    db: &Connection,
    query: &ParsedQuery,
) -> Result<(Option<Vec<i64>>, bool)> {
    let ext_list = resolve_ext_candidates(db, &query.exts)?;
    if let Some(ref el) = ext_list {
        if el.is_empty() {
            return Ok((Some(Vec::new()), false));
        }
    }

    // Handle explicit `path:` / slash-containing tokens using the small `dirs` table + filename grams
    let mut path_lists: Vec<Vec<i64>> = Vec::new();
    let mut name_trigrams: Vec<i64> = Vec::new();
    let mut prefix2_grams: Vec<i64> = Vec::new();

    for token in &query.tokens {
        if token.match_path {
            if let Some(last_slash) = token.text.rfind('/') {
                let dir_part = &token.text[..=last_slash];
                let name_part = &token.text[last_slash + 1..];
                let dir_blocks = find_blocks_by_dir_substr(db, dir_part, 2048)?;
                if dir_blocks.is_empty() {
                    return Ok((Some(Vec::new()), false));
                }
                path_lists.push(dir_blocks);
                if name_part.len() >= 3 {
                    sample_trigrams(name_part.as_bytes(), &mut name_trigrams);
                } else if name_part.len() == 2 {
                    let nb = name_part.as_bytes();
                    prefix2_grams.push(prefix2_gram(nb[0], nb[1]));
                }
            } else {
                // `path:abc` (no slash): match either filename OR parent directory path
                let dir_blocks = find_blocks_by_dir_substr(db, &token.text, 1024)?;
                let mut fn_grams = Vec::new();
                sample_trigrams(token.text.as_bytes(), &mut fn_grams);
                if !fn_grams.is_empty() {
                    let fn_blocks = intersect_grams(db, &fn_grams, None)?;
                    let combined = union_sorted(dir_blocks, fn_blocks);
                    if combined.is_empty() {
                        return Ok((Some(Vec::new()), false));
                    }
                    path_lists.push(combined);
                } else if !dir_blocks.is_empty() {
                    // Short `path:ab` without trigrams -> fall back to bounded full scan
                    return Ok((ext_list, false));
                }
            }
        } else {
            let b = token.text.as_bytes();
            if b.len() >= 3 {
                sample_trigrams(b, &mut name_trigrams);
            } else if b.len() == 2 {
                prefix2_grams.push(prefix2_gram(b[0], b[1]));
            }
        }
    }

    name_trigrams.sort_unstable();
    name_trigrams.dedup();
    prefix2_grams.sort_unstable();
    prefix2_grams.dedup();

    // Strongest case: 3-byte filename trigrams, `path:` dir lists, or `ext:` filters
    if !name_trigrams.is_empty() || !path_lists.is_empty() || ext_list.is_some() {
        let mut lists = path_lists;
        if !name_trigrams.is_empty() || ext_list.is_some() {
            let g_blocks = intersect_grams(db, &name_trigrams, ext_list)?;
            if g_blocks.is_empty() {
                return Ok((Some(Vec::new()), false));
            }
            lists.push(g_blocks);
        }
        lists.sort_by_key(|v| v.len());
        let mut acc = lists.remove(0);
        for nl in lists {
            acc = intersect_sorted(&acc, &nl);
            if acc.is_empty() {
                break;
            }
        }
        return Ok((Some(acc), false));
    }

    // Fast 2-byte prefix path (e.g. "qq", "vs", "py")
    if !prefix2_grams.is_empty() {
        let blocks = intersect_grams(db, &prefix2_grams, None)?;
        return Ok((Some(blocks), true));
    }

    Ok((None, false))
}

fn resolve_fuzzy_candidates(db: &Connection, query: &ParsedQuery) -> Result<Option<Vec<i64>>> {
    let mut req_grams = Vec::new();
    for token in &query.tokens {
        for ch in token.text.chars() {
            if ch.len_utf8() >= 3 {
                let mut buf = [0u8; 4];
                let s = ch.encode_utf8(&mut buf).as_bytes();
                req_grams.push(((s[0] as i64) << 16) | ((s[1] as i64) << 8) | (s[2] as i64));
            }
        }
    }
    req_grams.sort_unstable();
    req_grams.dedup();

    let ext_list = resolve_ext_candidates(db, &query.exts)?;
    if req_grams.is_empty() && ext_list.is_none() {
        return Ok(None);
    }
    Ok(Some(intersect_grams(db, &req_grams, ext_list)?))
}

#[inline]
fn block_passes_exact_pruning(
    bytes: &[u8],
    query: &ParsedQuery,
    dir_hits: &[DirectoryMatch],
    finders: &[Finder<'_>],
) -> bool {
    for ((token, position), finder) in query.tokens.iter().zip(dir_hits).zip(finders) {
        let found = match *position {
            DirectoryMatch::Found(_) => true,
            DirectoryMatch::NameOnly => finder.find(bytes).is_some(),
            DirectoryMatch::Crosses { split, .. } => {
                let tail = &token.text.as_bytes()[split..];
                tail.is_empty() || memchr::memmem::find(bytes, tail).is_some()
            }
            DirectoryMatch::Missing => false,
        };
        if !found && !(cfg!(unix) && token.match_path && memchr::memchr(b'\\', bytes).is_some()) {
            return false;
        }
    }
    true
}

#[inline]
fn block_passes_fuzzy_pruning(bytes: &[u8], required_bytes: &[u8]) -> bool {
    for &b in required_bytes {
        if memchr::memchr(b, bytes).is_none() {
            return false;
        }
    }
    true
}

#[inline]
fn exact_budget_exceeded(started: Instant, scanned_blocks: usize, matches: usize, limit: usize) -> bool {
    if scanned_blocks < MIN_BLOCKS_BEFORE_BUDGET {
        return false;
    }
    let ms = started.elapsed().as_millis();
    if matches >= limit.saturating_mul(4) && ms >= EXACT_SOFT_BUDGET_MS {
        return true;
    }
    if matches >= limit && ms >= EXACT_MED_BUDGET_MS {
        return true;
    }
    ms >= EXACT_HARD_BUDGET_MS
}

fn process_block_exact(
    dir: &str,
    dir_lower_stored: &str,
    dir_depth_stored: u16,
    mut bytes: &[u8],
    query: &ParsedQuery,
    finders: &[Finder<'_>],
    dir_hits: &mut Vec<DirectoryMatch>,
    exact: &mut std::collections::BinaryHeap<Hit>,
    matches: &mut usize,
    order: &mut usize,
    limit: usize,
) -> Result<()> {
    let fallback;
    let (path, depth) = if !dir_lower_stored.is_empty() {
        (dir_lower_stored, dir_depth_stored)
    } else {
        fallback = dir_lower_and_depth(dir);
        (fallback.0.as_str(), fallback.1)
    };

    dir_hits.clear();
    dir_hits.extend(query.tokens.iter().map(|t| DirectoryMatch::new(path, t)));

    if !block_passes_exact_pruning(bytes, query, dir_hits, finders) {
        return Ok(());
    }

    while !bytes.is_empty() {
        let item = next(&mut bytes)?;
        *order += 1;
        let entry = IndexedEntry {
            dir_hits,
            name: item.name,
            lower: item.lower,
            prefix: path,
            depth,
            is_dir: item.is_dir,
        };
        if !passes_filters(&entry, query) {
            continue;
        }
        let Some(score) = score_entry_fast(&entry, query) else {
            continue;
        };
        *matches += 1;
        if exact.len() == limit {
            if exact.peek().unwrap().0.score >= score {
                continue;
            }
            exact.pop();
        }
        exact.push(Hit(
            SearchEntryDto {
                name: item.name.to_owned(),
                parent_dir: dir.to_owned(),
                path: Path::new(dir)
                    .join(item.name)
                    .to_string_lossy()
                    .into_owned(),
                is_dir: item.is_dir,
                ext: entry.ext().to_owned(),
                size: item.size as f64,
                modified_ms: item.mtime as f64,
                score,
            },
            *order,
        ));
    }
    Ok(())
}

fn process_block_fuzzy(
    dir: &str,
    dir_lower_stored: &str,
    dir_depth_stored: u16,
    mut bytes: &[u8],
    query: &ParsedQuery,
    required_bytes: &[u8],
    fuzzy: &mut std::collections::BinaryHeap<Hit>,
    approx: &mut usize,
    order: &mut usize,
    limit: usize,
) -> Result<()> {
    if !block_passes_fuzzy_pruning(bytes, required_bytes) {
        return Ok(());
    }
    let fallback;
    let (path, depth) = if !dir_lower_stored.is_empty() {
        (dir_lower_stored, dir_depth_stored)
    } else {
        fallback = dir_lower_and_depth(dir);
        (fallback.0.as_str(), fallback.1)
    };
    while !bytes.is_empty() {
        let item = next(&mut bytes)?;
        *order += 1;
        let entry = IndexedEntry {
            dir_hits: &[],
            name: item.name,
            lower: item.lower,
            prefix: path,
            depth,
            is_dir: item.is_dir,
        };
        if !passes_filters(&entry, query) {
            continue;
        }
        let Some(score) = score_entry_name_fuzzy(&entry, query) else {
            continue;
        };
        *approx += 1;
        if fuzzy.len() == limit {
            if fuzzy.peek().unwrap().0.score >= score {
                continue;
            }
            fuzzy.pop();
        }
        fuzzy.push(Hit(
            SearchEntryDto {
                name: item.name.to_owned(),
                parent_dir: dir.to_owned(),
                path: Path::new(dir)
                    .join(item.name)
                    .to_string_lossy()
                    .into_owned(),
                is_dir: item.is_dir,
                ext: entry.ext().to_owned(),
                size: item.size as f64,
                modified_ms: item.mtime as f64,
                score,
            },
            *order,
        ));
    }
    Ok(())
}

fn scan_block_ids_exact(
    tx: &Connection,
    e: &FileSearchEngine,
    block_ids: &[i64],
    visited: &mut HashSet<i64>,
    query: &ParsedQuery,
    finders: &[Finder<'_>],
    dir_hits: &mut Vec<DirectoryMatch>,
    exact: &mut std::collections::BinaryHeap<Hit>,
    matches: &mut usize,
    order: &mut usize,
    limit: usize,
    seq: u64,
    started: Instant,
) -> Result<bool> {
    if block_ids.is_empty() {
        return Ok(true);
    }
    let mut stmt = tx.prepare_cached(
        "SELECT d.path, d.lower_path, d.depth, b.data FROM blocks b JOIN dirs d ON d.id=b.dir WHERE b.rowid=?",
    )?;
    let mut scanned = 0usize;
    for &block_id in block_ids {
        if !visited.insert(block_id) {
            continue;
        }
        if scanned % 16 == 0 {
            if e.search_seq.load(Ordering::Relaxed) != seq {
                return Ok(false);
            }
            if exact_budget_exceeded(started, scanned, *matches, limit) {
                break;
            }
        }
        scanned += 1;
        let mut rows = stmt.query([block_id])?;
        if let Some(row) = rows.next()? {
            let dir = row.get_ref(0)?.as_str()?;
            let dir_lower = row.get_ref(1)?.as_str()?;
            let dir_depth = row.get::<_, i64>(2).unwrap_or(0).max(0) as u16;
            let bytes = row.get_ref(3)?.as_blob()?;
            process_block_exact(
                dir,
                dir_lower,
                dir_depth,
                bytes,
                query,
                finders,
                dir_hits,
                exact,
                matches,
                order,
                limit,
            )?;
        }
    }
    Ok(true)
}

fn scan_all_blocks_exact(
    tx: &Connection,
    e: &FileSearchEngine,
    visited: &mut HashSet<i64>,
    query: &ParsedQuery,
    finders: &[Finder<'_>],
    dir_hits: &mut Vec<DirectoryMatch>,
    exact: &mut std::collections::BinaryHeap<Hit>,
    matches: &mut usize,
    order: &mut usize,
    limit: usize,
    seq: u64,
    started: Instant,
) -> Result<bool> {
    let mut stmt = tx.prepare_cached(
        "SELECT b.rowid, d.path, d.lower_path, d.depth, b.data FROM blocks b JOIN dirs d ON d.id=b.dir",
    )?;
    let mut rows = stmt.query([])?;
    let mut scanned = 0usize;
    while let Some(row) = rows.next()? {
        if scanned % 16 == 0 {
            if e.search_seq.load(Ordering::Relaxed) != seq {
                return Ok(false);
            }
            if exact_budget_exceeded(started, scanned, *matches, limit) {
                break;
            }
        }
        scanned += 1;
        let block_id: i64 = row.get(0)?;
        if !visited.is_empty() && !visited.insert(block_id) {
            continue;
        }
        let dir = row.get_ref(1)?.as_str()?;
        let dir_lower = row.get_ref(2)?.as_str()?;
        let dir_depth = row.get::<_, i64>(3).unwrap_or(0).max(0) as u16;
        let bytes = row.get_ref(4)?.as_blob()?;
        process_block_exact(
            dir,
            dir_lower,
            dir_depth,
            bytes,
            query,
            finders,
            dir_hits,
            exact,
            matches,
            order,
            limit,
        )?;
    }
    Ok(true)
}

pub(super) fn search(
    e: &FileSearchEngine,
    query: &ParsedQuery,
    limit: usize,
    seq: u64,
) -> Result<(Vec<SearchEntryDto>, usize)> {
    let started = Instant::now();
    let db_path = e.storage_dir.read().unwrap().join(DB);
    let mut reader_guard = e.reader.lock().unwrap();
    if e.search_seq.load(Ordering::Relaxed) != seq {
        return Ok((vec![], 0));
    }
    let reopen = match reader_guard.as_ref() {
        Some((cached_path, _)) => cached_path != &db_path,
        None => true,
    };
    if reopen {
        *reader_guard = Some((db_path, open(e, false)?));
    }
    let db = &mut reader_guard.as_mut().unwrap().1;
    let tx = db.transaction()?;

    let use_grams = e.gram_ready.load(Ordering::Acquire);
    let finders: Vec<Finder<'_>> = query
        .tokens
        .iter()
        .map(|t| Finder::new(t.text.as_bytes()))
        .collect();

    let mut exact = std::collections::BinaryHeap::<Hit>::new();
    let (mut matches, mut order) = (0usize, 0usize);
    let mut dir_hits = Vec::with_capacity(query.tokens.len());
    let mut visited = HashSet::<i64>::new();

    // Stage 1: Filename-indexed exact pass (1–5ms typical)
    let (primary_candidates, prefix2_only) = if use_grams {
        resolve_primary_candidates(&tx, query)?
    } else {
        (None, false)
    };

    match primary_candidates {
        Some(block_ids) => {
            if !scan_block_ids_exact(
                &tx,
                e,
                &block_ids,
                &mut visited,
                query,
                &finders,
                &mut dir_hits,
                &mut exact,
                &mut matches,
                &mut order,
                limit,
                seq,
                started,
            )? {
                return Ok((vec![], 0));
            }
            // If 2-byte prefix fast-path did not fill `limit`, run a bounded substring scan
            // (so e.g. "rs" still finds "main.rs" within <=50ms).
            if prefix2_only
                && matches < limit
                && started.elapsed().as_millis() < EXACT_MED_BUDGET_MS
            {
                if !scan_all_blocks_exact(
                    &tx,
                    e,
                    &mut visited,
                    query,
                    &finders,
                    &mut dir_hits,
                    &mut exact,
                    &mut matches,
                    &mut order,
                    limit,
                    seq,
                    started,
                )? {
                    return Ok((vec![], 0));
                }
            }
        }
        None => {
            if !scan_all_blocks_exact(
                &tx,
                e,
                &mut visited,
                query,
                &finders,
                &mut dir_hits,
                &mut exact,
                &mut matches,
                &mut order,
                limit,
                seq,
                started,
            )? {
                return Ok((vec![], 0));
            }
        }
    }

    // Stage 1b: Parent-directory match supplement ONLY when filename matches < limit
    // and we still have time budget (preserves path-token matching without polluting gram_chunks).
    if use_grams
        && !prefix2_only
        && matches < limit
        && started.elapsed().as_millis() < EXACT_MED_BUDGET_MS
        && query.tokens.iter().any(|t| !t.match_path && t.text.len() >= 2)
    {
        if let Some(longest) = query
            .tokens
            .iter()
            .filter(|t| !t.match_path && t.text.len() >= 2)
            .max_by_key(|t| t.text.len())
        {
            let dir_blocks = find_blocks_by_dir_substr(&tx, &longest.text, 256)?;
            if !dir_blocks.is_empty()
                && !scan_block_ids_exact(
                    &tx,
                    e,
                    &dir_blocks,
                    &mut visited,
                    query,
                    &finders,
                    &mut dir_hits,
                    &mut exact,
                    &mut matches,
                    &mut order,
                    limit,
                    seq,
                    started,
                )?
            {
                return Ok((vec![], 0));
            }
        }
    }

    if matches > 0 || e.search_seq.load(Ordering::Relaxed) != seq {
        return Ok((
            exact
                .into_sorted_vec()
                .into_iter()
                .take(limit)
                .map(|h| h.0)
                .collect(),
            matches,
        ));
    }

    // Stage 2: Bounded fuzzy subsequence fallback ONLY when exact pass found 0 matches
    let can_fuzzy = !query.tokens.is_empty()
        && query
            .tokens
            .iter()
            .all(|t| !t.match_path && t.text.len() >= 2);
    if !can_fuzzy {
        return Ok((vec![], 0));
    }

    let mut required_bytes: Vec<u8> = Vec::new();
    for token in &query.tokens {
        for &b in token.text.as_bytes() {
            if !required_bytes.contains(&b) {
                required_bytes.push(b);
            }
        }
    }

    let fuzzy_started = Instant::now();
    let mut fuzzy = std::collections::BinaryHeap::<Hit>::new();
    let mut approx = 0usize;
    let fuzzy_candidates = if use_grams {
        resolve_fuzzy_candidates(&tx, query)?
    } else {
        None
    };

    match fuzzy_candidates {
        Some(block_ids) => {
            if !block_ids.is_empty() {
                let mut stmt = tx.prepare_cached(
                    "SELECT d.path, d.lower_path, d.depth, b.data FROM blocks b JOIN dirs d ON d.id=b.dir WHERE b.rowid=?",
                )?;
                for (idx, block_id) in block_ids.into_iter().enumerate() {
                    if idx % 16 == 0 {
                        if e.search_seq.load(Ordering::Relaxed) != seq {
                            return Ok((vec![], 0));
                        }
                        if idx >= MIN_BLOCKS_BEFORE_BUDGET
                            && fuzzy_started.elapsed().as_millis() >= FUZZY_BUDGET_MS
                        {
                            break;
                        }
                    }
                    let mut rows = stmt.query([block_id])?;
                    if let Some(row) = rows.next()? {
                        let dir = row.get_ref(0)?.as_str()?;
                        let dir_lower = row.get_ref(1)?.as_str()?;
                        let dir_depth = row.get::<_, i64>(2).unwrap_or(0).max(0) as u16;
                        let bytes = row.get_ref(3)?.as_blob()?;
                        process_block_fuzzy(
                            dir,
                            dir_lower,
                            dir_depth,
                            bytes,
                            query,
                            &required_bytes,
                            &mut fuzzy,
                            &mut approx,
                            &mut order,
                            limit,
                        )?;
                    }
                }
            }
        }
        None => {
            let mut stmt = tx.prepare_cached(
                "SELECT d.path, d.lower_path, d.depth, b.data FROM blocks b JOIN dirs d ON d.id=b.dir",
            )?;
            let mut rows = stmt.query([])?;
            let mut seen = 0usize;
            while let Some(row) = rows.next()? {
                if seen % 16 == 0 {
                    if e.search_seq.load(Ordering::Relaxed) != seq {
                        return Ok((vec![], 0));
                    }
                    if seen >= MIN_BLOCKS_BEFORE_BUDGET
                        && fuzzy_started.elapsed().as_millis() >= FUZZY_BUDGET_MS
                    {
                        break;
                    }
                }
                seen += 1;
                let dir = row.get_ref(0)?.as_str()?;
                let dir_lower = row.get_ref(1)?.as_str()?;
                let dir_depth = row.get::<_, i64>(2).unwrap_or(0).max(0) as u16;
                let bytes = row.get_ref(3)?.as_blob()?;
                process_block_fuzzy(
                    dir,
                    dir_lower,
                    dir_depth,
                    bytes,
                    query,
                    &required_bytes,
                    &mut fuzzy,
                    &mut approx,
                    &mut order,
                    limit,
                )?;
            }
        }
    }

    Ok((
        fuzzy
            .into_sorted_vec()
            .into_iter()
            .take(limit)
            .map(|h| h.0)
            .collect(),
        approx,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Fixture {
        root: PathBuf,
        engine: FileSearchEngine,
    }
    impl Fixture {
        fn new(label: &str) -> Self {
            let root = std::env::temp_dir().join(format!(
                "obox-{}-{}-{}",
                std::process::id(),
                label,
                now_epoch_ms()
            ));
            fs::create_dir_all(root.join("files/Docs")).unwrap();
            let engine = FileSearchEngine::new();
            *engine.storage_dir.write().unwrap() = root.join("cache");
            Self { root, engine }
        }
        fn build(&self, mode: u8) -> Summary {
            scan(&self.engine, vec![self.root.join("files")], 0, mode).unwrap()
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            if let Ok(mut g) = self.engine.reader.lock() {
                *g = None;
            }
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    #[test]
    fn full_incremental_and_cancelled_rebuild() {
        let f = Fixture::new("scan");
        let docs = f.root.join("files/Docs");
        fs::write(docs.join("ABC报告.TXT"), b"abc").unwrap();
        let e = &f.engine;
        e.publish(f.build(MODE_FULL));
        assert!(e.gram_ready.load(Ordering::Acquire));
        assert!(e.gram_bucket_count.load(Ordering::Relaxed) > 0);
        assert_eq!(e.search("ext:txt abc报告", 10).entries[0].size, 3.);
        assert_eq!(e.search("file: path:docs/abc", 10).total_matches, 1);
        assert_eq!(e.search("dir:docs", 10).total_matches, 1);
        assert_eq!(e.search("path:abc", 10).total_matches, 1);
        assert_eq!(e.search("path:docs/", 10).total_matches, 1);
        assert_eq!(e.search("path:other/abc", 10).total_matches, 0);
        assert_eq!(e.search("*.TXT", 10).total_matches, 1);
        assert_eq!(e.search("file:ac报", 10).total_matches, 1);
        assert_eq!(e.search("file:ac报 ext:txt", 10).total_matches, 1);
        assert_eq!(e.search("ext:txt abc", 1).total_matches, 1);
        // Short 1-char, 2-char prefix, 2-char substring, and parent-dir queries
        assert!(e.search("a", 10).total_matches >= 1);
        assert_eq!(e.search("ab", 10).total_matches, 1);
        assert_eq!(e.search("bc", 10).total_matches, 1);
        assert!(e.search("docs", 10).total_matches >= 2);
        assert_eq!(f.build(MODE_INCREMENTAL).count, 2);
        assert_eq!(e.reused_dirs.load(Ordering::Relaxed), 2);
        fs::write(docs.join("abc.bin"), b"a").unwrap();
        fs::write(docs.join("ABC报告.TXT"), b"abcd").unwrap();
        open(e, true)
            .unwrap()
            .execute(
                "UPDATE dirs SET stamp=0 WHERE path=?",
                [docs.to_string_lossy()],
            )
            .unwrap();
        let s = f.build(MODE_INCREMENTAL);
        assert_eq!((s.count, s.added, s.updated), (3, 1, 1));
        assert_eq!(e.search("file:abc", 1).entries.len(), 1);
        assert!(scan(e, vec![f.root.join("files")], 42, MODE_FULL).is_err());
        assert_eq!(load(e, 0).unwrap().unwrap().count, 3);
        assert_eq!(e.search("file:abc", 10).total_matches, 2);
        fs::remove_dir_all(&docs).unwrap();
        open(e, true)
            .unwrap()
            .execute("UPDATE dirs SET stamp=0", [])
            .unwrap();
        let s = f.build(MODE_INCREMENTAL);
        assert_eq!((s.count, s.removed), (0, 3));
    }

    #[test]
    fn block_boundaries_and_bad_input() {
        let mut buf = vec![];
        for i in 0..4096 {
            append(&mut buf, &format!("File{i}"), false, i, 7).unwrap();
        }
        let mut bytes = &buf[..];
        for i in 0..4096 {
            let item = next(&mut bytes).unwrap();
            assert_eq!(item.lower, format!("file{i}"));
            assert_eq!(item.size, i);
        }
        assert!(bytes.is_empty());
        assert!(next(&mut &buf[..22]).is_err());
    }

    #[test]
    fn migrate_legacy_versions_and_restart() {
        for version in [1u32, 2, 3] {
            let f = Fixture::new(&format!("legacy{version}"));
            let e = &f.engine;
            let path = e.cache_file_path();
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            let mut buf = format!("OBOXIDX{version}").into_bytes();
            buf.extend(version.to_le_bytes());
            buf.extend([0; 57]);
            if version == 3 {
                buf.extend(1u32.to_le_bytes());
                buf.extend(4u32.to_le_bytes());
                buf.extend(b"docs");
                buf.extend([0; 12]);
            }
            buf.extend(1u32.to_le_bytes());
            let mut string = |value: &str| {
                buf.extend((value.len() as u32).to_le_bytes());
                buf.extend(value.as_bytes());
            };
            string("Test.TXT");
            if version == 3 {
                buf.extend([0; 7]);
            } else {
                string("docs/Test.TXT");
                if version == 1 {
                    string("docs");
                }
                buf.extend([0, 3, 0, 0, 0, b't', b'x', b't']);
            }
            buf.extend([0; 16]);
            fs::write(&path, buf).unwrap();
            e.publish(load(e, 0).unwrap().unwrap());
            assert_eq!(e.search("test.txt", 1).entries[0].name, "Test.TXT");
            fs::remove_file(path).unwrap();
            assert_eq!(load(e, 0).unwrap().unwrap().count, 1);
        }
    }
}
