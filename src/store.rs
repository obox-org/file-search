//! Persistent directory blocks. Readers use a WAL snapshot and a bounded page
//! cache, so even a large rebuild can run alongside searches of the old index.
use super::*;
use rusqlite::{params, Connection, OpenFlags, OptionalExtension};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const BLOCK: usize = 64 * 1024;
pub(super) const DB: &str = "file-search-v3.sqlite";

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Summary {
    #[serde(default)]
    pub dirs: usize,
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
            "PRAGMA mmap_size=0; PRAGMA cache_size=-1024; PRAGMA temp_store=FILE; PRAGMA journal_mode=WAL; PRAGMA synchronous=NORMAL; PRAGMA journal_size_limit=4194304;
            CREATE TABLE IF NOT EXISTS summary(id INTEGER PRIMARY KEY, data TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS dirs(id INTEGER PRIMARY KEY, path TEXT UNIQUE, stamp INTEGER, n INTEGER DEFAULT 0);
            CREATE TABLE IF NOT EXISTS blocks(dir INTEGER, data BLOB);
            CREATE INDEX IF NOT EXISTS by_dir ON blocks(dir);",
        )?;
    } else {
        db.execute_batch("PRAGMA mmap_size=0; PRAGMA cache_size=-512; PRAGMA temp_store=FILE;")?;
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

// Repeated directory prefixes are stored once. Each record has a fixed header,
// followed by its UTF-8 name and (only if different) the case-folded name.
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
fn flush(db: &Connection, dir: i64, buf: &mut Vec<u8>, n: usize) -> Result<()> {
    if !buf.is_empty() {
        db.prepare_cached("INSERT INTO blocks VALUES(?,?)")?
            .execute(params![dir, &*buf])?;
        db.prepare_cached("UPDATE dirs SET n=n+? WHERE id=?")?
            .execute(params![n, dir])?;
        buf.clear();
    }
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
        let _ = db.execute_batch("PRAGMA shrink_memory;");
        return Ok(Some(serde_json::from_str(&raw)?));
    }
    let legacy = e.cache_file_path();
    if !legacy.exists() {
        return Ok(None);
    }
    let tx = db.transaction()?;
    tx.execute_batch("DELETE FROM blocks; DELETE FROM dirs;")?;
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
        tx.prepare_cached("INSERT INTO dirs(id,path,stamp) VALUES(?,?,?)")?
            .execute(params![i + 1, path, read_u64(&mut r)?])?;
    }
    s.count = read_u32(&mut r)? as usize;
    if s.count > MAX_INDEX_ENTRIES {
        return Err("invalid entry count".into());
    }
    let mut skip = Vec::new();
    let mut buf = Vec::with_capacity(BLOCK);
    let mut current = String::new();
    let (mut id, mut n) = (0, 0);
    for i in 0..s.count {
        if i % 4096 == 0 {
            check(e, gen)?;
            e.scanned_count.store(i, Ordering::Relaxed);
        }
        // V3 entries reference the directory table. Ignore trailing in-memory search accelerators.
        if v3 {
            let name = read_str(&mut r)?;
            let dir = read_u32(&mut r)? as usize;
            if dir >= dirs {
                return Err("invalid directory reference".into());
            }
            r.read_exact(&mut [0; 2])?;
            let next = (dir + 1) as i64;
            if id != next || buf.len() >= BLOCK {
                flush(&tx, id, &mut buf, n)?;
                n = 0;
                id = next;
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
            flush(&tx, id, &mut buf, n)?;
            n = 0;
            if id == 0 || current != parent {
                tx.prepare_cached("INSERT OR IGNORE INTO dirs(path,stamp) VALUES(?,0)")?
                    .execute([parent])?;
                id = tx
                    .prepare_cached("SELECT id FROM dirs WHERE path=?")?
                    .query_row([parent], |r| r.get(0))?;
                current = parent.to_owned();
            }
        }
        append(&mut buf, name, is_dir, read_u64(&mut r)?, read_u64(&mut r)?)?;
        n += 1;
    }
    flush(&tx, id, &mut buf, n)?;
    check(e, gen)?;
    save(&tx, &mut s)?;
    tx.commit()?;
    let _ = db.execute_batch("PRAGMA wal_checkpoint(TRUNCATE); PRAGMA shrink_memory;");
    drop(db);
    trim_process_memory_after_scan();
    Ok(Some(s))
}

// The traversal queue and comparison table spill to disk, even for a single
// directory containing millions of children. Never collect a tree in RAM.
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
    tx.execute_batch("CREATE TEMP TABLE queue(id INTEGER PRIMARY KEY AUTOINCREMENT, path TEXT UNIQUE, depth INTEGER);
        CREATE TEMP TABLE previous(name TEXT PRIMARY KEY, is_dir INTEGER, size INTEGER, mtime INTEGER) WITHOUT ROWID;")?;
    if !incremental {
        tx.execute_batch("DELETE FROM blocks; DELETE FROM dirs; DELETE FROM summary;")?
    }
    for root in &s.roots {
        tx.execute(
            "INSERT OR IGNORE INTO queue(path,depth) VALUES(?,0)",
            [root],
        )?;
    }
    // With no complete snapshot yet, expose committed batches for early searches.
    // No summary is written until completion. An interrupted first build restarts
    // cleanly. Rebuilds and incremental changes stay atomic for existing readers.
    let first = !incremental && !e.has_full_index.load(Ordering::Relaxed);
    let mut published = 0;
    let mut last_publish = Instant::now();
    let mut cursor = 0i64;
    let mut buf = Vec::with_capacity(BLOCK);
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
            let id: i64 = tx
                .prepare_cached(
                    "INSERT INTO dirs(path,stamp) VALUES(?,?)
                 ON CONFLICT(path) DO UPDATE SET stamp=excluded.stamp,n=0 RETURNING id",
                )?
                .query_row(params![path, stamp], |r| r.get(0))?;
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
                                    s.updated += 1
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
                            flush(&tx, id, &mut buf, n)?;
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
            flush(&tx, id, &mut buf, n)?;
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
            tx.execute_batch("COMMIT; BEGIN IMMEDIATE;")?;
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
        tx.execute_batch("DELETE FROM blocks WHERE dir IN (SELECT id FROM dirs WHERE path NOT IN (SELECT path FROM queue));
            DELETE FROM dirs WHERE path NOT IN (SELECT path FROM queue);")?;
    }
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

pub(super) fn search(
    e: &FileSearchEngine,
    query: &ParsedQuery,
    limit: usize,
    seq: u64,
) -> Result<(Vec<SearchEntryDto>, usize)> {
    let mut db = open(e, false)?;
    let tx = db.transaction()?;
    let can_fuzzy = !query.tokens.is_empty()
        && query
            .tokens
            .iter()
            .all(|t| !t.match_path && t.text.len() >= 2);
    // For filtered searches try a block-pruned exact pass first. Only pay for
    // fuzzy matching if the exact pass cannot fill the list. Both passes see
    // the same SQLite snapshot, even across a concurrent index commit.
    let result = if can_fuzzy && !query.exts.is_empty() {
        let exact_res = scan_matches(&tx, e, query, limit, seq, false)?;
        if exact_res.1 >= limit || e.search_seq.load(Ordering::Relaxed) != seq {
            Ok(exact_res)
        } else {
            scan_matches(&tx, e, query, limit, seq, can_fuzzy)
        }
    } else {
        scan_matches(&tx, e, query, limit, seq, can_fuzzy)
    };
    drop(tx);
    let _ = db.execute_batch("PRAGMA shrink_memory;");
    result
}

fn scan_matches(
    db: &Connection,
    e: &FileSearchEngine,
    query: &ParsedQuery,
    limit: usize,
    seq: u64,
    can_fuzzy: bool,
) -> Result<(Vec<SearchEntryDto>, usize)> {
    let mut stmt =
        db.prepare("SELECT dirs.path,blocks.data FROM blocks JOIN dirs ON dirs.id=blocks.dir")?;
    let mut rows = stmt.query([])?;
    let mut exact = std::collections::BinaryHeap::<Hit>::new();
    let mut fuzzy = std::collections::BinaryHeap::<Hit>::new();
    let (mut matches, mut approx, mut order) = (0, 0, 0);
    let mut dir_hits = Vec::with_capacity(query.tokens.len());
    while let Some(row) = rows.next()? {
        if e.search_seq.load(Ordering::Relaxed) != seq {
            return Ok((vec![], 0));
        }
        let dir = row.get_ref(0)?.as_str()?;
        let mut bytes = row.get_ref(1)?.as_blob()?;
        let (mut path, mut depth) = normalize_path_lower_and_depth(dir);
        if !path.ends_with('/') && !path.is_empty() {
            path.push('/');
            depth = depth.saturating_add(1)
        }
        dir_hits.clear();
        dir_hits.extend(query.tokens.iter().map(|t| DirectoryMatch::new(&path, t)));

        // Once only exact matches can affect the answer, reject whole blocks
        // using a required substring. False positives are fine: the scorer still
        // checks every surviving record. A Unix backslash can normalize to '/'.
        if !can_fuzzy || matches >= limit {
            let mut skip = false;
            for (token, position) in query.tokens.iter().zip(&dir_hits) {
                let required = match *position {
                    DirectoryMatch::Found(_) => continue,
                    DirectoryMatch::NameOnly => token.text.as_bytes(),
                    DirectoryMatch::Crosses { split, .. } => &token.text.as_bytes()[split..],
                    DirectoryMatch::Missing => &[],
                };
                if (required.is_empty() || memchr::memmem::find(bytes, required).is_none())
                    && !(cfg!(unix) && token.match_path && memchr::memchr(b'\\', bytes).is_some())
                {
                    skip = true;
                    break;
                }
            }
            if skip {
                continue;
            }
        }
        while !bytes.is_empty() {
            let item = next(&mut bytes)?;
            order += 1;
            let entry = IndexedEntry {
                dir_hits: &dir_hits,
                name: item.name,
                lower: item.lower,
                prefix: &path,
                depth,
                is_dir: item.is_dir,
            };
            if !passes_filters(&entry, query) {
                continue;
            }
            let (pool, score) = if let Some(score) = score_entry_fast(&entry, query) {
                matches += 1;
                (&mut exact, score)
            } else if can_fuzzy && matches < limit {
                let Some(score) = score_entry_name_fuzzy(&entry, query) else {
                    continue;
                };
                approx += 1;
                (&mut fuzzy, score)
            } else {
                continue;
            };
            if pool.len() == limit {
                if pool.peek().unwrap().0.score >= score {
                    continue;
                }
                pool.pop();
            }
            pool.push(Hit(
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
                order,
            ));
        }
    }
    if matches < limit {
        exact.append(&mut fuzzy);
        matches += approx;
    }
    Ok((
        exact
            .into_sorted_vec()
            .into_iter()
            .take(limit)
            .map(|h| h.0)
            .collect(),
        matches,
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
