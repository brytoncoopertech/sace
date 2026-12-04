//! Persistent `SQLite` WAL `ObjectStore` with O(k) delta snapshots, materialized HEAD & reverse-edge
//! indexes, `SQLite` FTS5 trigram symbol search, bounded RAM cache, and delta-chain-safe exact GC.
//!
//! Directly implements the architectures formally verified in:
//!   - `models/memory.qnt` + `proofs/SACE/Memory.lean` (bounded RAM, O(k) storage, exact GC)
//!   - `models/delta.qnt`  + `proofs/SACE/Delta.lean`  (delta equivalence, HEAD/edge coherence, delta-GC closure)

use rusqlite::{Connection, OptionalExtension, params};
use sace_engine::{
    CommitPins, DeltaCommit, ExportProvenance, GitSyncLanding, ObjectStore, ScoredSymbol,
    SearchFilter, StoreError,
};
use sace_model::{
    Commit, CommitId, Container, ContainerId, EdgeKind, RefName, ScopeKey, Snapshot, SnapshotId,
    SymbolId, SymbolVersion, VersionHash,
};
use serde::Serialize;
use serde::de::DeserializeOwned;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::io::Read as _;
use std::path::Path;
use std::sync::{Mutex, MutexGuard, PoisonError};

/// Current `SQLite` `PRAGMA user_version` for the main SACE repository store ([`SqliteStore`]).
///
/// Governs the repository store only; the separate external dependency cache ([`dep_index`])
/// versions its own cache files via [`dep_index::DEP_INDEX_FORMAT`].
///
/// - `0`: legacy pre-versioning databases (upgraded in place to `1` on writer open).
/// - `1`: baseline schema version covering all tables initialized by [`SqliteStore`] and
///   [`durable_tx`].
/// - `> SCHEMA_VERSION`: created by a newer version of SACE; refused fail-closed without
///   mutating the database.
pub const SCHEMA_VERSION: u32 = 1;

/// Read `PRAGMA user_version` from `conn` and fail closed if the database was created by a newer
/// (or invalid negative) schema version. Returns the validated version (`0..=SCHEMA_VERSION`)
/// without mutating the database.
pub(crate) fn check_schema_version(conn: &Connection) -> Result<u32, StoreError> {
    let raw: i64 = conn
        .query_row("PRAGMA user_version", [], |row| row.get(0))
        .map_err(backend)?;
    if raw < 0 {
        return Err(StoreError::Backend(format!(
            "invalid SACE database schema version {raw} (this binary supports up to v{SCHEMA_VERSION}); database header may be corrupted"
        )));
    }
    if raw > i64::from(SCHEMA_VERSION) {
        return Err(StoreError::Backend(format!(
            "database was created by a newer version of SACE (schema v{raw}, this binary supports up to v{SCHEMA_VERSION}); upgrade SACE to open this database"
        )));
    }
    u32::try_from(raw).map_err(backend)
}

// ── Blob codec ──────────────────────────────────────────────────────────────
//
// `symbol_blobs.payload` / `container_blobs.payload` are stored as `b"ZSTD"` + a zstd frame of the
// `serde_json` encoding. Rows written by older builds are raw JSON (they start with `b"{"`) and
// are decoded as-is, so old and new rows can live side by side in one database.

/// 4-byte magic prefix marking a zstd-compressed blob payload.
const ZSTD_MAGIC: &[u8; 4] = b"ZSTD";

const ZSTD_LEVEL: i32 = 3;

/// Hard cap on any decompressed blob payload (64 MiB). Defends against corrupt or crafted zstd
/// frames whose header declares a huge content size (e.g. 2^62 bytes) or unknown-size zip bombs.
const MAX_BLOB_BYTES: u64 = 64 * 1024 * 1024;

/// `snapshots.sym_hashes` / `ctr_hashes` are no longer written; the indexed `snapshot_*` tables are
/// the only source of truth. Non-empty values are only found in rows written by older builds.
const EMPTY_MANIFEST: &str = "{}";

/// `snapshot_ctr_deltas.container_hash` of a container DELETED by that delta (`delete_container`).
/// Never a real hash (those are 64 hex chars), so every resolver treats it as "absent from this
/// snapshot onward" while parent snapshots keep their container rows intact.
const CTR_TOMBSTONE: &str = "";

/// How far back `changed_containers_between` walks a delta chain looking for the base snapshot
/// before giving up (callers then diff full snapshots).
const MAX_CHANGED_DELTA_STEPS: usize = 256;

/// The long-lived ref (`sace_mcp::branches::MAIN_REF`) whose materialized HEAD index is never
/// handed to a diverging branch: when a branch takes its first delta commit while this ref still
/// sits on the shared parent snapshot, the branch gets an O(k) overlay over it instead (#77).
const PRIMARY_REF: &str = "main";

/// `head_overlay_masks.kind` of a symbol id an overlay hides from its base index (#77).
const MASK_SYM: i64 = 0;

/// `head_overlay_masks.kind` of a container id an overlay hides from its base index (#77).
const MASK_CTR: i64 = 1;

/// Key (made unique by `fresh_index_key`) of the ONE overlay that keeps a GC-pinned parent
/// snapshot indexed when its ref advances past it (#284).
const PIN_OVERLAY_KEY: &str = "__pin";

/// Overlays with at most this many symbol rows are never materialized (#77).
const OVERLAY_MIN_MATERIALIZE_ROWS: i64 = 2_048;

/// A committing overlay holding more than `1 / OVERLAY_MATERIALIZE_DIVISOR` of its base's symbol
/// rows is materialized: its reads would otherwise pay for a large merge on every query (#77).
const OVERLAY_MATERIALIZE_DIVISOR: i64 = 4;

thread_local! {
    // Lazily-created per-thread contexts; creation failure (allocation) is surfaced as a
    // `StoreError::Backend` on first use instead of aborting the thread.
    static ZSTD_COMPRESSOR: RefCell<Option<zstd::bulk::Compressor<'static>>> =
        const { RefCell::new(None) };
    static ZSTD_DECOMPRESSOR: RefCell<Option<zstd::bulk::Decompressor<'static>>> =
        const { RefCell::new(None) };
}

/// Upper bound on the trigrams combined with `AND` in one body-index query. Any subset of a pattern's
/// trigrams is a sound pre-filter (every hit is re-checked with `str::contains`); the cap keeps
/// very long patterns from expanding into thousands of posting-list intersections.
const MAX_QUERY_TRIGRAMS: usize = 24;

/// FTS5 query matching every body that contains all (up to [`MAX_QUERY_TRIGRAMS`]) distinct
/// 3-character windows of `pattern` (which must have >= 3 chars). Each trigram is a quoted
/// single-token string (`"` doubled), so no FTS5 syntax in `pattern` is ever interpreted.
fn trigram_and_query(pattern: &str) -> String {
    let chars: Vec<char> = pattern.chars().collect();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut terms: Vec<String> = Vec::new();
    for w in chars.windows(3) {
        let tri: String = w.iter().collect();
        if seen.insert(tri.clone()) {
            terms.push(format!("\"{}\"", tri.replace('"', "\"\"")));
            if terms.len() == MAX_QUERY_TRIGRAMS {
                break;
            }
        }
    }
    terms.join(" AND ")
}

/// `LIMIT` parameter for a caller-supplied `usize` (saturating: a limit above `i64::MAX` means
/// "no limit" in practice).
fn sql_limit(limit: usize) -> i64 {
    i64::try_from(limit).unwrap_or(i64::MAX)
}

fn backend(e: impl std::fmt::Display) -> StoreError {
    StoreError::Backend(e.to_string())
}

/// Lock `m`, recovering the guard if a previous holder panicked. Production code in this
/// workspace cannot panic (`clippy::{unwrap,expect,panic}_used` are denied), and an unwinding
/// `rusqlite::Transaction` rolls itself back on drop, so a poisoned guard is still consistent.
fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// `(symbol_id -> version_hash, container_id -> container_hash)` of one snapshot.
type SnapshotManifest = (
    BTreeMap<SymbolId, VersionHash>,
    BTreeMap<ContainerId, String>,
);

fn codec_err(e: impl std::fmt::Display) -> StoreError {
    StoreError::SnapshotNotFound(format!("blob codec error: {e}"))
}

/// Serialize `value` to JSON and compress it into a `ZSTD`-prefixed blob payload.
fn encode_blob<T: Serialize>(value: &T) -> Result<Vec<u8>, StoreError> {
    let json = serde_json::to_vec(value).map_err(codec_err)?;
    let frame = ZSTD_COMPRESSOR.with(|cell| {
        let mut slot = cell.borrow_mut();
        if slot.is_none() {
            *slot = Some(zstd::bulk::Compressor::new(ZSTD_LEVEL).map_err(codec_err)?);
        }
        match slot.as_mut() {
            Some(c) => c.compress(&json).map_err(codec_err),
            None => Err(codec_err("zstd compressor unavailable")),
        }
    })?;
    let mut out = Vec::with_capacity(ZSTD_MAGIC.len() + frame.len());
    out.extend_from_slice(ZSTD_MAGIC);
    out.extend_from_slice(&frame);
    Ok(out)
}

/// Decode a blob payload: `ZSTD`-prefixed zstd frame, or a legacy raw JSON row.
fn decode_blob<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, StoreError> {
    let Some(frame) = bytes.strip_prefix(ZSTD_MAGIC.as_slice()) else {
        return serde_json::from_slice(bytes).map_err(codec_err);
    };
    let json = match zstd::zstd_safe::get_frame_content_size(frame) {
        Ok(Some(size)) if size > MAX_BLOB_BYTES => {
            return Err(codec_err(format!(
                "zstd frame declares {size} bytes, exceeding {MAX_BLOB_BYTES}-byte limit"
            )));
        }
        Ok(Some(size)) => {
            let capacity = usize::try_from(size).map_err(codec_err)?;
            ZSTD_DECOMPRESSOR.with(|cell| {
                let mut slot = cell.borrow_mut();
                if slot.is_none() {
                    *slot = Some(zstd::bulk::Decompressor::new().map_err(codec_err)?);
                }
                match slot.as_mut() {
                    Some(d) => d.decompress(frame, capacity).map_err(codec_err),
                    None => Err(codec_err("zstd decompressor unavailable")),
                }
            })?
        }
        _ => {
            let decoder = zstd::stream::read::Decoder::new(frame).map_err(codec_err)?;
            let mut out = Vec::new();
            decoder
                .take(MAX_BLOB_BYTES + 1)
                .read_to_end(&mut out)
                .map_err(codec_err)?;
            if u64::try_from(out.len()).unwrap_or(u64::MAX) > MAX_BLOB_BYTES {
                return Err(codec_err(format!(
                    "streaming zstd blob exceeded {MAX_BLOB_BYTES}-byte limit"
                )));
            }
            out
        }
    };
    serde_json::from_slice(&json).map_err(codec_err)
}

/// Merge a legacy JSON manifest (`{"id": "hash", ...}`) into `out`. `"{}"` is the common case.
fn merge_legacy_manifest(json: &str, out: &mut BTreeMap<String, String>) -> Result<(), StoreError> {
    if json == EMPTY_MANIFEST {
        return Ok(());
    }
    let m: BTreeMap<String, String> = serde_json::from_str(json).map_err(codec_err)?;
    out.extend(m);
    Ok(())
}

/// Strictly bounded deterministic LRU cache for small snapshots (`entries.len() <= capacity`).
/// Large monorepo snapshots (> `MAX_CACHED_SNAP_SYMS`) are NEVER retained in Rust RAM and are
/// served directly from `SQLite` WAL indexes + FTS5 + OS mmap!
const MAX_CACHED_SNAP_SYMS: usize = 2_000;

#[derive(Debug)]
struct BoundedSnapshotCache {
    capacity: usize,
    order: VecDeque<SnapshotId>,
    entries: BTreeMap<SnapshotId, Snapshot>,
}

impl BoundedSnapshotCache {
    fn new(capacity: usize) -> Self {
        Self {
            capacity,
            order: VecDeque::new(),
            entries: BTreeMap::new(),
        }
    }

    fn get(&mut self, id: &str) -> Option<Snapshot> {
        let snap = self.entries.get(id)?.clone();
        self.touch(id);
        Some(snap)
    }

    fn insert(&mut self, id: SnapshotId, snap: Snapshot) {
        if self.capacity == 0 || snap.symbols.len() > MAX_CACHED_SNAP_SYMS {
            return;
        }
        if self.entries.contains_key(&id) {
            self.entries.insert(id.clone(), snap);
            self.touch(&id);
            return;
        }
        while self.entries.len() >= self.capacity {
            if let Some(victim) = self.order.pop_front() {
                self.entries.remove(&victim);
            } else {
                break;
            }
        }
        self.order.push_back(id.clone());
        self.entries.insert(id, snap);
    }

    fn touch(&mut self, id: &str) {
        if let Some(pos) = self.order.iter().position(|x| x == id)
            && let Some(key) = self.order.remove(pos)
        {
            self.order.push_back(key);
        }
    }

    fn retain_only(&mut self, keep: &BTreeSet<SnapshotId>) {
        self.entries.retain(|k, _| keep.contains(k));
        self.order.retain(|k| keep.contains(k));
    }

    fn len(&self) -> usize {
        self.entries.len()
    }
}

/// Live memory & disk accounting stats for observability and tests.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct StoreStats {
    pub ram_cache_entries: usize,
    pub ram_cache_capacity: usize,
    pub disk_snapshots: usize,
    pub disk_symbol_blobs: usize,
    pub disk_container_blobs: usize,
    pub disk_commits: usize,
    pub active_pins: usize,
    /// Materialized HEAD indexes (`head_refs_synced`).
    #[serde(default)]
    pub head_indexes: usize,
    /// Overlay HEAD indexes (`head_overlays`), including pinned-base overlays (#284).
    #[serde(default)]
    pub head_overlays: usize,
}

/// Persistent `SQLite` WAL MVCC store with O(k) delta commits, FTS5 trigram search, reverse-edge
/// indexes, bounded RAM cache, and delta-parent-closure exact GC.
pub struct SqliteStore {
    conn: Mutex<Connection>,
    cache: Mutex<BoundedSnapshotCache>,
    /// Pooled read-only WAL connections for concurrent reads (empty: reads use `conn`).
    readers: ReadPool,
}

impl std::fmt::Debug for SqliteStore {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // `try_lock`: formatting must never block (or deadlock while the caller holds a guard).
        let mut d = f.debug_struct("SqliteStore");
        match self.cache.try_lock() {
            Ok(cache) => d.field("cached_snapshots", &cache.len()),
            Err(_) => d.field("cached_snapshots", &"<locked>"),
        };
        d.finish_non_exhaustive()
    }
}

impl SqliteStore {
    fn conn(&self) -> MutexGuard<'_, Connection> {
        lock(&self.conn)
    }

    fn cache(&self) -> MutexGuard<'_, BoundedSnapshotCache> {
        lock(&self.cache)
    }

    /// Lease a connection for one read-only call: a pooled read-only WAL connection inside a
    /// fresh read transaction, else (empty pool on `:memory:`, or `BEGIN` failed) the writer
    /// connection. Never call while holding another lease or the writer guard: neither the
    /// slots nor the writer mutex are re-entrant.
    fn read_conn(&self) -> ReadConn<'_> {
        if let Some(guard) = self.readers.lease() {
            if !guard.is_autocommit() {
                let _ = guard.execute_batch("ROLLBACK");
            }
            if guard.execute_batch("BEGIN DEFERRED").is_ok() {
                return ReadConn {
                    guard,
                    in_read_tx: true,
                };
            }
        }
        ReadConn {
            guard: self.conn(),
            in_read_tx: false,
        }
    }

    /// Number of pooled read-only connections (`0`: every read uses the writer connection).
    pub fn read_pool_size(&self) -> usize {
        self.readers.len()
    }

    /// Open (or create) a file-backed store with [`DEFAULT_READ_POOL_SIZE`] pooled read-only
    /// WAL connections.
    pub fn open(path: impl AsRef<Path>, cache_cap: usize) -> Result<Self, StoreError> {
        Self::open_with_pool(path, cache_cap, DEFAULT_READ_POOL_SIZE)
    }

    /// Open (or create) a store whose read-only `ObjectStore` calls run concurrently on
    /// `read_pool_size` read-only WAL connections. `0`, or a `:memory:` / empty path (a private
    /// database a second connection cannot share), routes every read through the writer.
    pub fn open_with_pool(
        path: impl AsRef<Path>,
        cache_cap: usize,
        read_pool_size: usize,
    ) -> Result<Self, StoreError> {
        let path = path.as_ref();
        let conn =
            Connection::open(path).map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        let mut store = Self::init_conn(conn, cache_cap)?;
        let private_db = path.as_os_str().is_empty() || path == Path::new(":memory:");
        if read_pool_size > 0 && !private_db {
            store.readers = ReadPool::open(path, read_pool_size)?;
        }
        Ok(store)
    }

    pub fn open_in_memory(cache_cap: usize) -> Result<Self, StoreError> {
        let conn = Connection::open_in_memory()
            .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        Self::init_conn(conn, cache_cap)
    }

    fn init_conn(mut conn: Connection, cache_cap: usize) -> Result<Self, StoreError> {
        // Fail closed BEFORE `PRAGMA journal_mode = WAL` or any DDL so a database created by a
        // newer version of SACE is never mutated on disk.
        let existing_version = check_schema_version(&conn)?;

        conn.execute_batch(
            r"
            PRAGMA journal_mode = WAL;
            PRAGMA synchronous = NORMAL;
            PRAGMA foreign_keys = ON;
            PRAGMA cache_size = -16384;
            PRAGMA mmap_size = 268435456;
            PRAGMA temp_store = MEMORY;

            -- Deduplicated immutable content-addressed blobs (written ONCE per unique hash)
            CREATE TABLE IF NOT EXISTS symbol_blobs (
                version_hash TEXT PRIMARY KEY,
                payload      BLOB NOT NULL
            );

            CREATE TABLE IF NOT EXISTS container_blobs (
                container_hash TEXT PRIMARY KEY,
                payload        BLOB NOT NULL
            );

            -- Base (`parent_snapshot_id IS NULL`) or O(k) delta (`parent_snapshot_id IS NOT NULL`) snapshots
            CREATE TABLE IF NOT EXISTS snapshots (
                snapshot_id        TEXT PRIMARY KEY,
                parent_snapshot_id TEXT,
                sym_hashes         TEXT NOT NULL,
                ctr_hashes         TEXT NOT NULL
            );

            -- Base snapshot indexed tables (populated once for base snapshots)
            CREATE TABLE IF NOT EXISTS snapshot_symbols (
                snapshot_id  TEXT NOT NULL,
                symbol_id    TEXT NOT NULL,
                version_hash TEXT NOT NULL,
                display_name TEXT NOT NULL,
                namespace    TEXT NOT NULL DEFAULT 'value',
                container_id TEXT NOT NULL,
                alive        INTEGER NOT NULL,
                PRIMARY KEY (snapshot_id, symbol_id)
            ) WITHOUT ROWID;
            CREATE INDEX IF NOT EXISTS idx_ss_ctr
                ON snapshot_symbols(snapshot_id, container_id, alive);

            CREATE TABLE IF NOT EXISTS snapshot_containers (
                snapshot_id    TEXT NOT NULL,
                container_id   TEXT NOT NULL,
                container_hash TEXT NOT NULL,
                path_meta      TEXT NOT NULL,
                PRIMARY KEY (snapshot_id, container_id)
            ) WITHOUT ROWID;
            CREATE INDEX IF NOT EXISTS idx_sc_path
                ON snapshot_containers(snapshot_id, path_meta);

            -- Sparse O(k) delta tables (k rows per delta commit, NEVER N rows!)
            CREATE TABLE IF NOT EXISTS snapshot_sym_deltas (
                snapshot_id  TEXT NOT NULL,
                symbol_id    TEXT NOT NULL,
                version_hash TEXT NOT NULL,
                display_name TEXT NOT NULL,
                namespace    TEXT NOT NULL DEFAULT 'value',
                container_id TEXT NOT NULL,
                alive        INTEGER NOT NULL,
                PRIMARY KEY (snapshot_id, symbol_id)
            ) WITHOUT ROWID;
            CREATE INDEX IF NOT EXISTS idx_ssd_ctr
                ON snapshot_sym_deltas(snapshot_id, container_id);

            CREATE TABLE IF NOT EXISTS snapshot_ctr_deltas (
                snapshot_id    TEXT NOT NULL,
                container_id   TEXT NOT NULL,
                container_hash TEXT NOT NULL,
                path_meta      TEXT NOT NULL,
                PRIMARY KEY (snapshot_id, container_id)
            ) WITHOUT ROWID;
            CREATE INDEX IF NOT EXISTS idx_scd_path
                ON snapshot_ctr_deltas(snapshot_id, path_meta);

            -- Materialized lightning-fast HEAD indexes per ref (SACE v3 §7, `proofs/SACE/Delta.lean`)
            CREATE TABLE IF NOT EXISTS head_refs_synced (
                ref_name    TEXT PRIMARY KEY,
                snapshot_id TEXT NOT NULL
            );

            CREATE TABLE IF NOT EXISTS head_symbols (
                ref_name     TEXT NOT NULL,
                symbol_id    TEXT NOT NULL,
                version_hash TEXT NOT NULL,
                display_name TEXT NOT NULL,
                namespace    TEXT NOT NULL,
                container_id TEXT NOT NULL,
                alive        INTEGER NOT NULL,
                PRIMARY KEY (ref_name, symbol_id)
            );
            CREATE INDEX IF NOT EXISTS idx_hs_ctr
                ON head_symbols(ref_name, container_id, alive, symbol_id);
            CREATE INDEX IF NOT EXISTS idx_hs_scope
                ON head_symbols(ref_name, container_id, namespace, display_name, alive);
            CREATE INDEX IF NOT EXISTS idx_hs_name
                ON head_symbols(ref_name, alive, display_name COLLATE NOCASE);

            CREATE TABLE IF NOT EXISTS head_containers (
                ref_name       TEXT NOT NULL,
                container_id   TEXT NOT NULL,
                container_hash TEXT NOT NULL,
                path_meta      TEXT NOT NULL,
                PRIMARY KEY (ref_name, container_id)
            ) WITHOUT ROWID;
            CREATE INDEX IF NOT EXISTS idx_hc_path
                ON head_containers(ref_name, path_meta);

            -- Reverse-dependency edge index: covering O(deg) sub-millisecond `callers` & `impacted`!
            CREATE TABLE IF NOT EXISTS head_edges (
                ref_name TEXT NOT NULL,
                from_id  TEXT NOT NULL,
                to_id    TEXT NOT NULL,
                PRIMARY KEY (ref_name, from_id, to_id)
            ) WITHOUT ROWID;
            CREATE INDEX IF NOT EXISTS idx_he_rev
                ON head_edges(ref_name, to_id, from_id);

            -- SQLite FTS5 trigram index for sub-millisecond substring `search_symbols` on 300k+ symbols!
            CREATE VIRTUAL TABLE IF NOT EXISTS head_symbols_fts USING fts5(
                ref_name UNINDEXED,
                symbol_id UNINDEXED,
                display_name,
                tokenize = 'trigram'
            );

            -- Body grep index (`grep_graph`): one FTS5 trigram row per LIVE head symbol, keyed by
            -- `rowid = head_bodies_fts_ids.id` (an INTEGER PRIMARY KEY owned by this index, so
            -- `VACUUM` never renumbers it) so per-symbol deletes are O(log n) rowid lookups, never
            -- a scan of the UNINDEXED columns. Contentless
            -- (`content=''`) and position-free (`detail=none`): bodies already live zstd-compressed
            -- in `symbol_blobs`, so only per-trigram rowid lists are stored; a query ANDs the
            -- pattern's trigrams and every candidate is re-read and re-checked against its blob.
            -- Trusted for a ref ONLY while `head_bodies_fts_synced.snapshot_id` equals that ref's
            -- synced HEAD; maintained inside the same transaction as the other `head_*` indexes.
            CREATE TABLE IF NOT EXISTS head_bodies_fts_synced (
                ref_name    TEXT PRIMARY KEY,
                snapshot_id TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS head_bodies_fts_ids (
                id        INTEGER PRIMARY KEY,
                ref_name  TEXT NOT NULL,
                symbol_id TEXT NOT NULL,
                UNIQUE (ref_name, symbol_id)
            );
            CREATE VIRTUAL TABLE IF NOT EXISTS head_bodies_fts USING fts5(
                ref_name UNINDEXED,
                symbol_id UNINDEXED,
                body,
                content = '',
                contentless_delete = 1,
                detail = none,
                tokenize = 'trigram case_sensitive 1'
            );

            -- Natural-language BM25 search index (`search_symbols` mode semantic / hybrid): one
            -- row per LIVE head symbol with identifier-split name / container-path / contract /
            -- doc token columns (`sace_engine::search`), porter-stemmed. Keyed exactly like
            -- `head_bodies_fts` (`rowid = head_search_fts_ids.id`, VACUUM-stable), and the ids
            -- side-table carries `container_id` + `kind` so `path_prefix` / `kind` filter
            -- BEFORE `LIMIT`. Contentless: tokens are derived data. Trusted for a ref ONLY while
            -- `head_search_fts_synced.snapshot_id` equals that ref's synced HEAD.
            CREATE TABLE IF NOT EXISTS head_search_fts_synced (
                ref_name    TEXT PRIMARY KEY,
                snapshot_id TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS head_search_fts_ids (
                id           INTEGER PRIMARY KEY,
                ref_name     TEXT NOT NULL,
                symbol_id    TEXT NOT NULL,
                container_id TEXT NOT NULL,
                kind         TEXT NOT NULL,
                UNIQUE (ref_name, symbol_id)
            );
            CREATE INDEX IF NOT EXISTS idx_hsfi_ctr
                ON head_search_fts_ids(ref_name, container_id);
            CREATE VIRTUAL TABLE IF NOT EXISTS head_search_fts USING fts5(
                name_tokens,
                path_tokens,
                contract_tokens,
                doc_tokens,
                content = '',
                contentless_delete = 1,
                tokenize = 'porter unicode61'
            );
            -- `Unresolved` edges of live head symbols (`callers` coverage reporting); maintained
            -- and synced together with `head_search_fts`.
            CREATE TABLE IF NOT EXISTS head_unresolved_edges (
                ref_name TEXT NOT NULL,
                from_id  TEXT NOT NULL,
                to_name  TEXT NOT NULL,
                PRIMARY KEY (ref_name, from_id, to_name)
            ) WITHOUT ROWID;

            -- Overlay HEAD indexes (#77): the HEAD index of a diverged ref is the materialized
            -- index `base_key` plus the overlay's OWN rows, kept in every `head_*` table above
            -- under the opaque key `ov_key` (complete per-symbol rows, so per-key joins stay
            -- valid). Additive: older DBs gain the (empty) tables on open.
            CREATE TABLE IF NOT EXISTS head_overlays (
                ov_key      TEXT PRIMARY KEY,
                base_key    TEXT NOT NULL,
                snapshot_id TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_ho_snap ON head_overlays(snapshot_id);
            CREATE INDEX IF NOT EXISTS idx_ho_base ON head_overlays(base_key);
            -- Symbol (`kind` 0) / container (`kind` 1) ids whose base row an overlay hides: the
            -- overlay's own row under `ov_key` is the HEAD record, and no row means absent.
            CREATE TABLE IF NOT EXISTS head_overlay_masks (
                ov_key TEXT NOT NULL,
                kind   INTEGER NOT NULL,
                id     TEXT NOT NULL,
                PRIMARY KEY (ov_key, kind, id)
            ) WITHOUT ROWID;

            -- Immutable multi-parent DAG commits
            CREATE TABLE IF NOT EXISTS commits (
                commit_id TEXT PRIMARY KEY,
                payload   TEXT NOT NULL
            );

            -- Mutable CAS refs
            CREATE TABLE IF NOT EXISTS refs (
                name      TEXT PRIMARY KEY,
                commit_id TEXT NOT NULL
            );

            -- Git commit SHA -> SACE commit id (`--import`, `sync_from_git`), so every `ref`
            -- parameter accepts a Git SHA or an unambiguous prefix. Additive: older DBs gain the
            -- (empty) table on open.
            CREATE TABLE IF NOT EXISTS git_commits (
                git_sha   TEXT PRIMARY KEY,
                commit_id TEXT NOT NULL
            ) WITHOUT ROWID;

            -- Tracking ref -> Git SHA it was last synced from + the SACE commit holding that sync
            -- (#55, `pull_from_git` / `sync_from_git` cursor). Additive: older DBs gain the
            -- (empty) table on open.
            CREATE TABLE IF NOT EXISTS git_ref_cursors (
                ref_name  TEXT PRIMARY KEY,
                git_sha   TEXT NOT NULL,
                commit_id TEXT NOT NULL
            ) WITHOUT ROWID;

            -- Export receipts (#56): provenance of every symbol version an export wrote to Git,
            -- so `sync_from_git` re-importing that exact version (GitHub squash / rebase merge)
            -- keeps it causally before newer local edits. Additive: older DBs gain the (empty)
            -- table on open.
            CREATE TABLE IF NOT EXISTS export_receipts (
                symbol_id    TEXT NOT NULL,
                version_hash TEXT NOT NULL,
                body_commit  TEXT NOT NULL,
                meta_commit  TEXT NOT NULL,
                last_commit  TEXT NOT NULL,
                PRIMARY KEY (symbol_id, version_hash)
            ) WITHOUT ROWID;

            -- Fail-closed `run_tests` gates of open MCP txs (`queue_on_busy`): a row means the
            -- tx may only commit after a passing test of exactly `tested_snapshot` (its base).
            -- Cleared in the same SQLite transaction that closes the tx's `mcp_txs` row.
            CREATE TABLE IF NOT EXISTS tx_test_gates (
                tx_id           INTEGER PRIMARY KEY,
                tested_snapshot TEXT NOT NULL
            );

            -- Active GC pins
            CREATE TABLE IF NOT EXISTS gc_pins (
                pin_id      TEXT NOT NULL,
                snapshot_id TEXT NOT NULL,
                PRIMARY KEY (pin_id, snapshot_id)
            ) WITHOUT ROWID;
            -- Pinned-base read indexes (#284) ask which pins hold one snapshot.
            CREATE INDEX IF NOT EXISTS idx_gc_pins_snap ON gc_pins(snapshot_id);
            ",
        )
        .map_err(|e| StoreError::SnapshotNotFound(format!("sqlite schema init failed: {e}")))?;
        durable_tx::init_schema(&conn)?;
        Self::retire_legacy_git_sync_intents(&mut conn)?;
        if existing_version < SCHEMA_VERSION {
            conn.execute_batch(&format!("PRAGMA user_version = {SCHEMA_VERSION};"))
                .map_err(backend)?;
        }

        Ok(Self {
            conn: Mutex::new(conn),
            cache: Mutex::new(BoundedSnapshotCache::new(cache_cap)),
            readers: ReadPool::disabled(),
        })
    }

    pub fn ensure_root(
        &mut self,
        root_snapshot: Snapshot,
        ref_name: &str,
    ) -> Result<CommitId, StoreError> {
        if let Ok(existing) = self.get_ref(ref_name) {
            return Ok(existing);
        }
        let snap_id = self.put_snapshot(root_snapshot)?;
        let root_commit = Commit::new(vec![], snap_id, "system", 0, BTreeSet::new());
        let cid = self.put_commit(root_commit)?;
        self.cas_ref(ref_name, None, cid.clone())?;
        Ok(cid)
    }

    pub fn head_snapshot(&self, ref_name: &str) -> Result<(Commit, Snapshot), StoreError> {
        let cid = self.get_ref(ref_name)?;
        let commit = self.get_commit(&cid)?;
        let snap = self.get_snapshot(&commit.snapshot_id)?;
        Ok((commit, snap))
    }

    pub fn stats(&self) -> StoreStats {
        let conn = self.conn();
        let cache = self.cache();
        let count = |table: &str| -> usize {
            conn.query_row(&format!("SELECT COUNT(*) FROM {table}"), [], |r| {
                r.get::<_, i64>(0)
            })
            .ok()
            .and_then(|n| usize::try_from(n).ok())
            .unwrap_or(0)
        };
        StoreStats {
            ram_cache_entries: cache.len(),
            ram_cache_capacity: cache.capacity,
            disk_snapshots: count("snapshots"),
            disk_symbol_blobs: count("symbol_blobs"),
            disk_container_blobs: count("container_blobs"),
            disk_commits: count("commits"),
            active_pins: count("gc_pins"),
            head_indexes: count("head_refs_synced"),
            head_overlays: count("head_overlays"),
        }
    }

    /// Whether reads of `snapshot_id` are answered by a HEAD index (materialized, or an overlay
    /// over one: a ref HEAD, or a GC-pinned base kept indexed, #284) rather than by the
    /// delta-chain fallback. Answers are identical either way; only their cost differs.
    pub fn has_head_index(&self, snapshot_id: &str) -> Result<bool, StoreError> {
        Ok(Self::head_idx(&self.read_conn(), snapshot_id)?.is_some())
    }

    /// Check if `snapshot_id` currently matches a materialized `head_*` index for some ref.
    fn find_synced_head_ref(conn: &Connection, snapshot_id: &str) -> Option<String> {
        conn.query_row(
            "SELECT ref_name FROM head_refs_synced WHERE snapshot_id = ?1 LIMIT 1",
            params![snapshot_id],
            |r| r.get::<_, String>(0),
        )
        .optional()
        .unwrap_or(None)
    }

    /// Keys (`head_refs_synced.ref_name`) of every materialized HEAD index synced to
    /// `snapshot_id`, in key order. A key is opaque: it names the ref that first built the index,
    /// and the index serves EVERY ref whose HEAD is at `snapshot_id` (zero-copy branches, #74).
    /// Databases written before #74 may hold one identical copy per ref.
    fn index_keys_at(conn: &Connection, snapshot_id: &str) -> Result<Vec<String>, StoreError> {
        let mut stmt = conn
            .prepare_cached(
                "SELECT ref_name FROM head_refs_synced WHERE snapshot_id = ?1 ORDER BY ref_name",
            )
            .map_err(backend)?;
        let rows = stmt
            .query_map(params![snapshot_id], |r| r.get(0))
            .map_err(backend)?;
        rows.collect::<Result<_, _>>().map_err(backend)
    }

    /// The snapshot of commit `commit_id` (`None` if the commit is unknown).
    fn commit_snapshot(
        conn: &Connection,
        commit_id: &str,
    ) -> Result<Option<SnapshotId>, StoreError> {
        let json: Option<String> = conn
            .prepare_cached("SELECT payload FROM commits WHERE commit_id = ?1")
            .map_err(backend)?
            .query_row(params![commit_id], |r| r.get(0))
            .optional()
            .map_err(backend)?;
        json.map(|j| Self::payload_snapshot(&j)).transpose()
    }

    /// `snapshot_id` of a serialized `Commit`, skipping (not building) its other fields.
    fn payload_snapshot(json: &str) -> Result<SnapshotId, StoreError> {
        #[derive(serde::Deserialize)]
        struct SnapshotOnly {
            snapshot_id: SnapshotId,
        }
        serde_json::from_str::<SnapshotOnly>(json)
            .map(|c| c.snapshot_id)
            .map_err(codec_err)
    }

    /// Every ref whose HEAD commit is at `snapshot_id`, read inside `conn`'s transaction.
    fn refs_at_snapshot(
        conn: &Connection,
        snapshot_id: &str,
    ) -> Result<BTreeSet<RefName>, StoreError> {
        let mut stmt = conn
            .prepare_cached(
                "SELECT r.name FROM refs r JOIN commits c ON c.commit_id = r.commit_id \
                 WHERE json_extract(c.payload, '$.snapshot_id') = ?1",
            )
            .map_err(backend)?;
        let rows = stmt
            .query_map(params![snapshot_id], |r| r.get::<_, String>(0))
            .map_err(backend)?;
        let mut out = BTreeSet::new();
        for row in rows {
            out.insert(row.map_err(backend)?);
        }
        Ok(out)
    }

    /// Key for a NEW index built on behalf of ref `name`: `name` itself unless an index (still
    /// serving other refs) already uses it, then `name#1`, `name#2`, ... Materialized and overlay
    /// keys share the `head_*` tables (#77), so both registries are checked: building under a
    /// live key would destroy another ref's index.
    fn fresh_index_key(conn: &Connection, name: &str) -> Result<String, StoreError> {
        let mut taken = conn
            .prepare_cached(
                "SELECT 1 FROM head_refs_synced WHERE ref_name = ?1 \
                 UNION ALL SELECT 1 FROM head_overlays WHERE ov_key = ?1",
            )
            .map_err(backend)?;
        let mut key = name.to_string();
        let mut n = 0u64;
        while taken.exists(params![key]).map_err(backend)? {
            n += 1;
            key = format!("{name}#{n}");
        }
        Ok(key)
    }

    /// Purge every row (structural, FTS5, sync markers, overlay masks and registration) of HEAD
    /// index `key`, materialized or overlay.
    fn drop_head_index_in_tx(tx: &rusqlite::Transaction<'_>, key: &str) -> Result<(), StoreError> {
        Self::delete_body_fts_rows(tx, key)?;
        tx.execute(
            "DELETE FROM head_search_fts WHERE rowid IN \
             (SELECT id FROM head_search_fts_ids WHERE ref_name = ?1)",
            params![key],
        )
        .map_err(backend)?;
        for sql in [
            "DELETE FROM head_search_fts_ids WHERE ref_name = ?1",
            "DELETE FROM head_unresolved_edges WHERE ref_name = ?1",
            "DELETE FROM head_search_fts_synced WHERE ref_name = ?1",
            "DELETE FROM head_symbols WHERE ref_name = ?1",
            "DELETE FROM head_containers WHERE ref_name = ?1",
            "DELETE FROM head_edges WHERE ref_name = ?1",
            "DELETE FROM head_symbols_fts WHERE ref_name = ?1",
            "DELETE FROM head_refs_synced WHERE ref_name = ?1",
            "DELETE FROM head_overlay_masks WHERE ov_key = ?1",
            "DELETE FROM head_overlays WHERE ov_key = ?1",
        ] {
            tx.execute(sql, params![key]).map_err(backend)?;
        }
        Ok(())
    }

    /// Keep the HEAD indexes coherent after ref `name` moved from `old` to `new` by a
    /// full-snapshot `cas_ref` (`ensure_root`, `create_branch`, merge, `sync_from_git`) inside
    /// `tx`. A `new` snapshot that is already indexed (materialized or overlay, e.g. a branch
    /// forked from another ref) is shared in O(1): no `head_*` row is copied. Otherwise a fresh
    /// index is materialized (reusing the key `name` when the index it left is now an orphan).
    fn repoint_head_index_in_tx(
        tx: &rusqlite::Transaction<'_>,
        name: &str,
        old: Option<&str>,
        new: &str,
    ) -> Result<(), StoreError> {
        match Self::head_idx(tx, new)? {
            Some(HeadIdx { key, ov: None }) if old == Some(new) => {
                // Re-pointed at its own HEAD: one-time body / search backfill of a legacy index.
                Self::rebuild_head_index_in_tx(tx, &key, new)?;
            }
            Some(_) => {}
            None => {
                // Frees the key `name` when the index it left behind is now an orphan.
                Self::prune_head_indexes_in_tx(tx, old.map_or(Dedupe::Nowhere, Dedupe::At))?;
                let key = Self::fresh_index_key(tx, name)?;
                Self::rebuild_head_index_in_tx(tx, &key, new)?;
            }
        }
        Self::prune_head_indexes_in_tx(tx, old.map_or(Dedupe::Nowhere, Dedupe::At))
    }

    /// Garbage-collect HEAD indexes inside `tx` (O(refs + indexes)). Afterwards:
    /// - pre-#74 per-ref duplicates of one materialized index are down to one where `dedupe`
    ///   says and at snapshots no ref's HEAD is at; overlays over a dropped duplicate move to the
    ///   survivor;
    /// - an overlay survives only at a ref HEAD or a GC-pinned snapshot (#284) with no
    ///   materialized index, at most one per snapshot, over a live base; a pin-only overlay that
    ///   outgrew its base ([`Self::overlay_outgrew_base`]) is dropped instead (its pinned reads
    ///   take the exact delta-chain fallback): a pin never costs a full index copy;
    /// - a materialized index survives at a ref HEAD or a GC-pinned snapshot (#284: kept, never
    ///   copied), or while an overlay is layered on it.
    ///
    /// Callers run it whenever a ref moves or a pin goes (`unpin`, `narrow_pin`, closed / reaped
    /// durable txs), so an overlay kept only for a pin is reclaimed with its last pin.
    fn prune_head_indexes_in_tx(
        tx: &rusqlite::Transaction<'_>,
        dedupe: Dedupe<'_>,
    ) -> Result<(), StoreError> {
        let heads = Self::ref_head_snapshots(tx)?;
        let pinned = Self::pinned_snapshots(tx)?;
        let materialized: Vec<(String, SnapshotId)> = {
            let mut stmt = tx
                .prepare_cached(
                    "SELECT ref_name, snapshot_id FROM head_refs_synced ORDER BY ref_name",
                )
                .map_err(backend)?;
            stmt.query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
                .map_err(backend)?
                .collect::<Result<_, _>>()
                .map_err(backend)?
        };
        let mut survivor: BTreeMap<SnapshotId, String> = BTreeMap::new();
        let mut kept: Vec<(String, SnapshotId)> = Vec::new();
        for (key, sid) in materialized {
            let dedupe_here = !heads.contains(&sid)
                || match dedupe {
                    Dedupe::Everywhere => true,
                    Dedupe::At(at) => at == sid,
                    Dedupe::Nowhere => false,
                };
            match survivor.get(&sid) {
                Some(keep) if dedupe_here => {
                    tx.prepare_cached("UPDATE head_overlays SET base_key = ?2 WHERE base_key = ?1")
                        .map_err(backend)?
                        .execute(params![key, keep])
                        .map_err(backend)?;
                    Self::drop_head_index_in_tx(tx, &key)?;
                }
                Some(_) => kept.push((key, sid)),
                None => {
                    survivor.insert(sid, key);
                }
            }
        }
        let overlays: Vec<(String, String, SnapshotId)> = {
            let mut stmt = tx
                .prepare_cached(
                    "SELECT ov_key, base_key, snapshot_id FROM head_overlays ORDER BY ov_key",
                )
                .map_err(backend)?;
            stmt.query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
                .map_err(backend)?
                .collect::<Result<_, _>>()
                .map_err(backend)?
        };
        let live_keys: BTreeSet<String> = survivor
            .values()
            .chain(kept.iter().map(|(k, _)| k))
            .cloned()
            .collect();
        let mut served: BTreeSet<SnapshotId> = survivor.keys().cloned().collect();
        let mut bases: BTreeSet<String> = BTreeSet::new();
        for (ov, base, sid) in overlays {
            let wanted = heads.contains(&sid)
                || (pinned.contains(&sid) && !Self::overlay_outgrew_base(tx, &ov, &base)?);
            if wanted && live_keys.contains(&base) && served.insert(sid) {
                bases.insert(base);
            } else {
                Self::drop_head_index_in_tx(tx, &ov)?;
            }
        }
        for (sid, key) in survivor {
            if !heads.contains(&sid) && !pinned.contains(&sid) && !bases.contains(&key) {
                Self::drop_head_index_in_tx(tx, &key)?;
            }
        }
        Ok(())
    }

    /// [`Self::prune_head_indexes_in_tx`] after GC pins were released inside `tx` (#284): drops
    /// the overlays only those pins kept alive (and a materialized base only they layered on).
    pub(crate) fn prune_pinned_indexes_in_tx(
        tx: &rusqlite::Transaction<'_>,
    ) -> Result<(), StoreError> {
        Self::prune_head_indexes_in_tx(tx, Dedupe::Nowhere)
    }

    /// Write the full `snapshot_symbols` / `snapshot_containers` rows of delta snapshot
    /// `snapshot_id` straight from its delta chain (base rows, then every delta oldest -> newest,
    /// minus deleted containers), for `gc_sweep` to compact a HEAD that has no materialized index
    /// (a ref left behind by #74). `Ok(false)` (nothing written) when a snapshot of the chain still
    /// carries a legacy JSON manifest, whose entries are not all in the indexed tables.
    fn materialize_base_rows_in_tx(
        tx: &rusqlite::Transaction<'_>,
        snapshot_id: &str,
    ) -> Result<bool, StoreError> {
        let chain = Self::delta_chain(tx, snapshot_id)?;
        {
            let mut legacy = tx
                .prepare_cached(
                    "SELECT sym_hashes != ?2 OR ctr_hashes != ?2 FROM snapshots WHERE snapshot_id = ?1",
                )
                .map_err(backend)?;
            for sid in &chain {
                if legacy
                    .query_row(params![sid, EMPTY_MANIFEST], |r| r.get::<_, bool>(0))
                    .map_err(backend)?
                {
                    return Ok(false);
                }
            }
        }
        let Some((base, deltas)) = chain.split_last() else {
            return Ok(false);
        };
        tx.execute(
            "INSERT OR REPLACE INTO snapshot_symbols(snapshot_id, symbol_id, version_hash, display_name, namespace, container_id, alive) \
             SELECT ?1, symbol_id, version_hash, display_name, namespace, container_id, alive \
             FROM snapshot_symbols WHERE snapshot_id = ?2",
            params![snapshot_id, base],
        )
        .map_err(backend)?;
        tx.execute(
            "INSERT OR REPLACE INTO snapshot_containers(snapshot_id, container_id, container_hash, path_meta) \
             SELECT ?1, container_id, container_hash, path_meta \
             FROM snapshot_containers WHERE snapshot_id = ?2",
            params![snapshot_id, base],
        )
        .map_err(backend)?;
        for d_sid in deltas.iter().rev() {
            tx.execute(
                "INSERT OR REPLACE INTO snapshot_symbols(snapshot_id, symbol_id, version_hash, display_name, namespace, container_id, alive) \
                 SELECT ?1, symbol_id, version_hash, display_name, namespace, container_id, alive \
                 FROM snapshot_sym_deltas WHERE snapshot_id = ?2",
                params![snapshot_id, d_sid],
            )
            .map_err(backend)?;
            tx.execute(
                "INSERT OR REPLACE INTO snapshot_containers(snapshot_id, container_id, container_hash, path_meta) \
                 SELECT ?1, container_id, container_hash, path_meta \
                 FROM snapshot_ctr_deltas WHERE snapshot_id = ?2",
                params![snapshot_id, d_sid],
            )
            .map_err(backend)?;
        }
        tx.execute(
            "DELETE FROM snapshot_containers WHERE snapshot_id = ?1 AND container_hash = ?2",
            params![snapshot_id, CTR_TOMBSTONE],
        )
        .map_err(backend)?;
        Ok(true)
    }

    /// A ref whose structural HEAD indexes AND body index are both synced to `snapshot_id`.
    fn find_body_fts_ref(
        conn: &Connection,
        snapshot_id: &str,
    ) -> Result<Option<String>, StoreError> {
        conn.query_row(
            "SELECT f.ref_name FROM head_bodies_fts_synced f \
             JOIN head_refs_synced h ON h.ref_name = f.ref_name AND h.snapshot_id = f.snapshot_id \
             WHERE f.snapshot_id = ?1 ORDER BY f.ref_name LIMIT 1",
            params![snapshot_id],
            |r| r.get(0),
        )
        .optional()
        .map_err(backend)
    }

    /// Walk `snapshots.parent_snapshot_id` from `snapshot_id` down to its base snapshot.
    /// Returns `[snapshot_id, parent, ..., base_snapshot_id]` (newest first).
    fn delta_chain(conn: &Connection, snapshot_id: &str) -> Result<Vec<SnapshotId>, StoreError> {
        let mut chain = Vec::new();
        let mut cur = snapshot_id.to_string();
        let mut stmt = conn
            .prepare_cached("SELECT parent_snapshot_id FROM snapshots WHERE snapshot_id = ?1")
            .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        for _ in 0..4096 {
            let row: Option<Option<String>> = stmt
                .query_row(params![cur], |r| r.get(0))
                .optional()
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let Some(parent_opt) = row else {
                return Err(StoreError::SnapshotNotFound(cur));
            };
            chain.push(cur);
            match parent_opt {
                Some(p) => cur = p,
                None => return Ok(chain),
            }
        }
        Err(StoreError::SnapshotNotFound(
            "delta chain cycle or overflow".into(),
        ))
    }

    /// Resolve ONE symbol's `version_hash` at ANY snapshot (O(1) on HEAD, O(depth) on historical delta).
    fn resolve_sym_hash(
        conn: &Connection,
        snapshot_id: &str,
        symbol_id: &str,
    ) -> Result<Option<VersionHash>, StoreError> {
        if let Some(idx) = Self::head_idx(conn, snapshot_id)? {
            let key = Self::row_key(conn, &idx, MASK_SYM, symbol_id)?;
            return conn
                .query_row(
                    "SELECT version_hash FROM head_symbols WHERE ref_name = ?1 AND symbol_id = ?2",
                    params![key, symbol_id],
                    |r| r.get::<_, String>(0),
                )
                .optional()
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()));
        }
        let chain = Self::delta_chain(conn, snapshot_id)?;
        Self::resolve_sym_hash_on_chain(conn, &chain, symbol_id)
    }

    fn resolve_sym_hash_on_chain(
        conn: &Connection,
        chain: &[SnapshotId],
        symbol_id: &str,
    ) -> Result<Option<VersionHash>, StoreError> {
        let (base_id, deltas) = chain
            .split_last()
            .ok_or_else(|| StoreError::SnapshotNotFound("missing base snapshot".into()))?;
        let mut d_stmt = conn
            .prepare_cached(
                "SELECT version_hash FROM snapshot_sym_deltas WHERE snapshot_id = ?1 AND symbol_id = ?2",
            )
            .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        for d_sid in deltas {
            if let Some(vh) = d_stmt
                .query_row(params![d_sid, symbol_id], |r| r.get::<_, String>(0))
                .optional()
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?
            {
                return Ok(Some(vh));
            }
        }
        conn.query_row(
            "SELECT version_hash FROM snapshot_symbols WHERE snapshot_id = ?1 AND symbol_id = ?2",
            params![base_id, symbol_id],
            |r| r.get::<_, String>(0),
        )
        .optional()
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))
    }

    /// Find a materialized descendant and the position of the requested snapshot in its chain.
    /// Body grep additionally requires a current body index on the descendant.
    fn indexed_descendant(
        conn: &Connection,
        snapshot_id: &str,
        needs_body_index: bool,
    ) -> Result<Option<(String, Vec<SnapshotId>, usize)>, StoreError> {
        let mut indexes = conn
            .prepare_cached(
                "SELECT h.ref_name, h.snapshot_id FROM head_refs_synced h \
             WHERE NOT ?1 OR EXISTS (SELECT 1 FROM head_bodies_fts_synced f \
             WHERE f.ref_name = h.ref_name AND f.snapshot_id = h.snapshot_id) ORDER BY h.ref_name",
            )
            .map_err(backend)?;
        let mut rows = indexes.query(params![needs_body_index]).map_err(backend)?;
        while let Some(row) = rows.next().map_err(backend)? {
            let key: String = row.get(0).map_err(backend)?;
            let head: String = row.get(1).map_err(backend)?;
            let chain = Self::delta_chain(conn, &head)?;
            if let Some(depth) = chain.iter().position(|id| id == snapshot_id) {
                return Ok(Some((key, chain, depth)));
            }
        }
        Ok(None)
    }

    /// Every historical match either still matches on HEAD or changed in an intervening delta.
    fn historical_symbol_candidates(
        conn: &Connection,
        sql: &str,
        key: &str,
        query: &str,
        newer: &[SnapshotId],
    ) -> Result<BTreeSet<SymbolId>, StoreError> {
        let mut hits = conn.prepare_cached(sql).map_err(backend)?;
        let mut ids = hits
            .query_map(params![query, key], |r| r.get::<_, String>(0))
            .map_err(backend)?
            .collect::<Result<BTreeSet<_>, _>>()
            .map_err(backend)?;
        let mut deltas = conn
            .prepare_cached("SELECT symbol_id FROM snapshot_sym_deltas WHERE snapshot_id = ?1")
            .map_err(backend)?;
        for id in newer {
            for sid in deltas
                .query_map(params![id], |r| r.get::<_, String>(0))
                .map_err(backend)?
            {
                ids.insert(sid.map_err(backend)?);
            }
        }
        Ok(ids)
    }

    fn grep_ancestor(
        conn: &Connection,
        snapshot_id: &str,
        pattern: &str,
        prefix: &str,
        limit: usize,
    ) -> Result<Option<Vec<SymbolVersion>>, StoreError> {
        let Some((key, chain, depth)) = Self::indexed_descendant(conn, snapshot_id, true)? else {
            return Ok(None);
        };
        let ids = Self::historical_symbol_candidates(
            conn,
            "SELECT m.symbol_id FROM head_bodies_fts f \
             CROSS JOIN head_bodies_fts_ids m ON m.id = f.rowid \
             WHERE head_bodies_fts MATCH ?1 AND m.ref_name = ?2",
            &key,
            &trigram_and_query(pattern),
            &chain[..depth],
        )?;
        let mut out = Vec::new();
        let mut matching_containers = BTreeMap::new();
        for sid in ids {
            let Some(hash) = Self::resolve_sym_hash_on_chain(conn, &chain[depth..], &sid)? else {
                continue;
            };
            let sv = Self::load_sym_blob(conn, &hash)?;
            if !sv.alive || !sv.body.contains(pattern) {
                continue;
            }
            if !prefix.is_empty() {
                let matches = if let Some(matches) = matching_containers.get(&sv.container_id) {
                    *matches
                } else {
                    let matches =
                        Self::resolve_ctr_hash_on_chain(conn, &chain[depth..], &sv.container_id)?
                            .map(|hash| Self::load_ctr_blob(conn, &hash))
                            .transpose()?
                            .is_some_and(|c| c.path_meta.starts_with(prefix));
                    matching_containers.insert(sv.container_id.clone(), matches);
                    matches
                };
                if !matches {
                    continue;
                }
            }
            out.push(sv);
            if out.len() == limit {
                break;
            }
        }
        Ok(Some(out))
    }

    fn grep_unindexed_history(
        conn: &Connection,
        snapshot_id: &str,
        pattern: &str,
        limit: usize,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        let chain = Self::delta_chain(conn, snapshot_id)?;
        let order: Vec<&str> = chain.iter().rev().map(String::as_str).collect();
        let (hashes, _) = Self::manifest_from_index(conn, &order)?;
        let mut out = Vec::new();
        for hash in hashes.into_values() {
            let sv = Self::load_sym_blob(conn, &hash)?;
            if sv.alive && sv.body.contains(pattern) {
                out.push(sv);
                if out.len() == limit {
                    break;
                }
            }
        }
        Ok(out)
    }

    /// Resolve ONE container's `container_hash` at ANY snapshot (O(1) on HEAD, O(depth) on historical delta).
    fn resolve_ctr_hash(
        conn: &Connection,
        snapshot_id: &str,
        container_id: &str,
    ) -> Result<Option<String>, StoreError> {
        if let Some(idx) = Self::head_idx(conn, snapshot_id)? {
            let key = Self::row_key(conn, &idx, MASK_CTR, container_id)?;
            return conn
                .query_row(
                    "SELECT container_hash FROM head_containers WHERE ref_name = ?1 AND container_id = ?2",
                    params![key, container_id],
                    |r| r.get::<_, String>(0),
                )
                .optional()
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()));
        }
        let chain = Self::delta_chain(conn, snapshot_id)?;
        Self::resolve_ctr_hash_on_chain(conn, &chain, container_id)
    }

    fn resolve_ctr_hash_on_chain(
        conn: &Connection,
        chain: &[SnapshotId],
        container_id: &str,
    ) -> Result<Option<String>, StoreError> {
        let (base_id, deltas) = chain
            .split_last()
            .ok_or_else(|| StoreError::SnapshotNotFound("missing base snapshot".into()))?;
        let mut d_stmt = conn
            .prepare_cached(
                "SELECT container_hash FROM snapshot_ctr_deltas WHERE snapshot_id = ?1 AND container_id = ?2",
            )
            .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        for d_sid in deltas {
            if let Some(ch) = d_stmt
                .query_row(params![d_sid, container_id], |r| r.get::<_, String>(0))
                .optional()
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?
            {
                return Ok((ch != CTR_TOMBSTONE).then_some(ch));
            }
        }
        conn.query_row(
            "SELECT container_hash FROM snapshot_containers WHERE snapshot_id = ?1 AND container_id = ?2",
            params![base_id, container_id],
            |r| r.get::<_, String>(0),
        )
        .optional()
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))
    }

    /// Each historical path index supplies candidates, rechecked against the latest row
    /// at the requested snapshot. A directory-existence query only needs the first live hit.
    fn historical_containers(
        conn: &Connection,
        snapshot_id: &str,
        prefix: &str,
        limit: usize,
    ) -> Result<Vec<Container>, StoreError> {
        let chain = Self::delta_chain(conn, snapshot_id)?;
        let (base, deltas) = chain
            .split_last()
            .ok_or_else(|| StoreError::SnapshotNotFound(snapshot_id.to_string()))?;
        let upper = Self::prefix_upper_bound(prefix);
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for (id, table) in deltas
            .iter()
            .map(|id| (id, "snapshot_ctr_deltas"))
            .chain(std::iter::once((base, "snapshot_containers")))
        {
            let range = if upper.is_some() {
                "AND path_meta < ?3"
            } else {
                "AND ?3 IS NULL"
            };
            let mut stmt = conn.prepare_cached(&format!(
                "SELECT container_id FROM {table} WHERE snapshot_id = ?1 AND path_meta >= ?2 {range}"
            )).map_err(backend)?;
            let mut rows = stmt.query(params![id, prefix, upper]).map_err(backend)?;
            while let Some(row) = rows.next().map_err(backend)? {
                let cid: String = row.get(0).map_err(backend)?;
                if seen.insert(cid.clone())
                    && let Some(hash) = Self::resolve_ctr_hash_on_chain(conn, &chain, &cid)?
                    && let Ok(container) = Self::load_ctr_blob(conn, &hash)
                    && container.path_meta.starts_with(prefix)
                {
                    out.push(container);
                    if out.len() == limit {
                        return Ok(out);
                    }
                }
            }
        }
        out.sort_by(|a, b| a.container_id.cmp(&b.container_id));
        Ok(out)
    }

    fn load_sym_blob(conn: &Connection, vh: &str) -> Result<SymbolVersion, StoreError> {
        let bytes: Vec<u8> = conn
            .query_row(
                "SELECT payload FROM symbol_blobs WHERE version_hash = ?1",
                params![vh],
                |r| r.get(0),
            )
            .map_err(|_| StoreError::SnapshotNotFound(format!("missing symbol blob {vh}")))?;
        decode_blob(&bytes)
    }

    /// Storage key of `sv`'s blob. Normally its `version_hash`; but `version_hash` deliberately
    /// does not cover `refs`, `sym_ver` or commit provenance, so a record that differs ONLY there
    /// (e.g. refs re-extracted after an imports edit, a re-committed body) would otherwise be
    /// silently dropped by `INSERT OR IGNORE` in favour of the older blob. Such a record gets the
    /// key `<version_hash>~<content hash prefix>` instead; every reader resolves blobs through the
    /// stored key column, so legacy rows and the common case stay byte-identical.
    fn symbol_blob_key(conn: &Connection, sv: &SymbolVersion) -> Result<String, StoreError> {
        let existing: Option<Vec<u8>> = conn
            .query_row(
                "SELECT payload FROM symbol_blobs WHERE version_hash = ?1",
                params![sv.version_hash],
                |r| r.get(0),
            )
            .optional()
            .map_err(backend)?;
        match existing {
            Some(bytes) if decode_blob::<SymbolVersion>(&bytes)? != *sv => Ok(format!(
                "{}~{}",
                sv.version_hash,
                &sace_model::content_hash(sv)[..16]
            )),
            _ => Ok(sv.version_hash.clone()),
        }
    }

    fn load_ctr_blob(conn: &Connection, ch: &str) -> Result<Container, StoreError> {
        let bytes: Vec<u8> = conn
            .query_row(
                "SELECT payload FROM container_blobs WHERE container_hash = ?1",
                params![ch],
                |r| r.get(0),
            )
            .map_err(|_| StoreError::SnapshotNotFound(format!("missing container blob {ch}")))?;
        decode_blob(&bytes)
    }

    /// Rebuild materialized `head_*` tables for `ref_name` from a base+delta snapshot inside `tx`.
    /// Called only on initial `ensure_root` or full-snapshot `cas_ref` (e.g. N-way merge); normal
    /// commits use `commit_delta` which updates ONLY the `k` modified rows in O(k)!
    fn rebuild_head_index_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        snapshot_id: &str,
    ) -> Result<(), StoreError> {
        let already: Option<String> = tx
            .query_row(
                "SELECT snapshot_id FROM head_refs_synced WHERE ref_name = ?1",
                params![ref_name],
                |r| r.get(0),
            )
            .optional()
            .unwrap_or(None);
        if already.as_deref() == Some(snapshot_id) {
            // The structural indexes are current, but a database written by an older build has
            // no (or a stale) body / search index: (re)build them once.
            Self::ensure_body_fts_in_tx(tx, ref_name, snapshot_id)?;
            return Self::ensure_search_fts_in_tx(tx, ref_name, snapshot_id);
        }

        let chain = Self::delta_chain(tx, snapshot_id)?;
        let (base_id, deltas) = chain
            .split_last()
            .ok_or_else(|| StoreError::SnapshotNotFound(snapshot_id.to_string()))?;

        tx.execute(
            "DELETE FROM head_symbols WHERE ref_name = ?1",
            params![ref_name],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        tx.execute(
            "DELETE FROM head_containers WHERE ref_name = ?1",
            params![ref_name],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        tx.execute(
            "DELETE FROM head_edges WHERE ref_name = ?1",
            params![ref_name],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        tx.execute(
            "DELETE FROM head_symbols_fts WHERE ref_name = ?1",
            params![ref_name],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

        // Fast bulk copy from base snapshot index (SQLite internal C loop — ~80ms for 315k rows!)
        tx.execute(
            "INSERT INTO head_symbols(ref_name, symbol_id, version_hash, display_name, namespace, container_id, alive) \
             SELECT ?1, symbol_id, version_hash, display_name, namespace, container_id, alive \
             FROM snapshot_symbols WHERE snapshot_id = ?2",
            params![ref_name, base_id],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

        tx.execute(
            "INSERT INTO head_containers(ref_name, container_id, container_hash, path_meta) \
             SELECT ?1, container_id, container_hash, path_meta \
             FROM snapshot_containers WHERE snapshot_id = ?2",
            params![ref_name, base_id],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

        // Apply deltas oldest -> newest
        for d_sid in deltas.iter().rev() {
            tx.execute(
                "INSERT INTO head_symbols(ref_name, symbol_id, version_hash, display_name, namespace, container_id, alive) \
                 SELECT ?1, symbol_id, version_hash, display_name, namespace, container_id, alive \
                 FROM snapshot_sym_deltas WHERE snapshot_id = ?2 \
                 ON CONFLICT(ref_name, symbol_id) DO UPDATE SET \
                   version_hash = excluded.version_hash, \
                   display_name = excluded.display_name, \
                   namespace = excluded.namespace, \
                   container_id = excluded.container_id, \
                   alive = excluded.alive",
                params![ref_name, d_sid],
            )
            .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

            tx.execute(
                "INSERT INTO head_containers(ref_name, container_id, container_hash, path_meta) \
                 SELECT ?1, container_id, container_hash, path_meta \
                 FROM snapshot_ctr_deltas WHERE snapshot_id = ?2 \
                 ON CONFLICT(ref_name, container_id) DO UPDATE SET \
                   container_hash = excluded.container_hash, \
                   path_meta = excluded.path_meta",
                params![ref_name, d_sid],
            )
            .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        }

        // Containers deleted by any delta in the chain are absent at HEAD.
        tx.execute(
            "DELETE FROM head_containers WHERE ref_name = ?1 AND container_hash = ?2",
            params![ref_name, CTR_TOMBSTONE],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

        // Populate FTS5 trigram index in one SQLite bulk statement!
        tx.execute(
            "INSERT INTO head_symbols_fts(ref_name, symbol_id, display_name) \
             SELECT ref_name, symbol_id, display_name FROM head_symbols \
             WHERE ref_name = ?1 AND alive = 1",
            params![ref_name],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

        // Populate reverse edges from live symbol blobs (streamed row-by-row -> O(1) RAM!)
        {
            let mut sel = tx
                .prepare(
                    "SELECT s.symbol_id, b.payload FROM head_symbols s \
                     JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                     WHERE s.ref_name = ?1 AND s.alive = 1",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut ins_edge = tx
                .prepare_cached(
                    "INSERT OR IGNORE INTO head_edges(ref_name, from_id, to_id) VALUES (?1, ?2, ?3)",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut rows = sel
                .query(params![ref_name])
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            while let Some(row) = rows
                .next()
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?
            {
                let from_id: String = row.get(0).unwrap_or_default();
                let bytes: Vec<u8> = row.get(1).unwrap_or_default();
                if let Ok(sv) = decode_blob::<SymbolVersion>(&bytes) {
                    for e in &sv.refs {
                        if e.kind != EdgeKind::Unresolved {
                            let _ = ins_edge.execute(params![ref_name, from_id, e.to]);
                        }
                    }
                    if let Some(pid) = &sv.parent_id {
                        let _ = ins_edge.execute(params![ref_name, from_id, pid]);
                    }
                }
            }
        }

        tx.execute(
            "INSERT INTO head_refs_synced(ref_name, snapshot_id) VALUES (?1, ?2) \
             ON CONFLICT(ref_name) DO UPDATE SET snapshot_id = excluded.snapshot_id",
            params![ref_name, snapshot_id],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

        Self::rebuild_body_fts_in_tx(tx, ref_name, snapshot_id)?;
        Self::rebuild_search_fts_in_tx(tx, ref_name, snapshot_id)
    }

    /// Rebuild `head_bodies_fts` for `ref_name` unless it is already synced to `snapshot_id`.
    /// Requires the structural `head_symbols` rows of `ref_name` to be at `snapshot_id`.
    fn ensure_body_fts_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        snapshot_id: &str,
    ) -> Result<(), StoreError> {
        if Self::body_fts_synced_snapshot(tx, ref_name)?.as_deref() == Some(snapshot_id) {
            return Ok(());
        }
        Self::rebuild_body_fts_in_tx(tx, ref_name, snapshot_id)
    }

    /// The snapshot `head_bodies_fts` of `ref_name` currently reflects (`None` if never built).
    fn body_fts_synced_snapshot(
        conn: &Connection,
        ref_name: &str,
    ) -> Result<Option<String>, StoreError> {
        conn.query_row(
            "SELECT snapshot_id FROM head_bodies_fts_synced WHERE ref_name = ?1",
            params![ref_name],
            |r| r.get(0),
        )
        .optional()
        .map_err(backend)
    }

    /// Full O(n) rebuild of the body index of `ref_name` from its (already current) `head_symbols`
    /// rows: used by `ensure_root`, full-snapshot `cas_ref` and the one-time legacy-DB backfill.
    fn rebuild_body_fts_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        snapshot_id: &str,
    ) -> Result<(), StoreError> {
        Self::delete_body_fts_rows(tx, ref_name)?;
        {
            let mut sel = tx
                .prepare(
                    "SELECT s.symbol_id, b.payload FROM head_symbols s \
                     JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                     WHERE s.ref_name = ?1 AND s.alive = 1",
                )
                .map_err(backend)?;
            let mut rows = sel.query(params![ref_name]).map_err(backend)?;
            while let Some(row) = rows.next().map_err(backend)? {
                let symbol_id: String = row.get(0).map_err(backend)?;
                let bytes: Vec<u8> = row.get(1).map_err(backend)?;
                let sv = decode_blob::<SymbolVersion>(&bytes)?;
                Self::put_body_row(tx, ref_name, &symbol_id, &sv.body)?;
            }
        }
        Self::mark_body_fts_synced(tx, ref_name, snapshot_id)
    }

    /// Drop every body-index row of `ref_name` and mark its index unsynced.
    fn delete_body_fts_rows(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
    ) -> Result<(), StoreError> {
        tx.execute(
            "DELETE FROM head_bodies_fts WHERE rowid IN \
             (SELECT id FROM head_bodies_fts_ids WHERE ref_name = ?1)",
            params![ref_name],
        )
        .map_err(backend)?;
        for sql in [
            "DELETE FROM head_bodies_fts_ids WHERE ref_name = ?1",
            "DELETE FROM head_bodies_fts_synced WHERE ref_name = ?1",
        ] {
            tx.execute(sql, params![ref_name]).map_err(backend)?;
        }
        Ok(())
    }

    /// Remove `symbol_id`'s body row of `ref_name` (if any), keeping its stable id.
    fn drop_body_row(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        symbol_id: &str,
    ) -> Result<Option<i64>, StoreError> {
        let id: Option<i64> = tx
            .prepare_cached(
                "SELECT id FROM head_bodies_fts_ids WHERE ref_name = ?1 AND symbol_id = ?2",
            )
            .map_err(backend)?
            .query_row(params![ref_name, symbol_id], |r| r.get(0))
            .optional()
            .map_err(backend)?;
        if let Some(id) = id {
            tx.prepare_cached("DELETE FROM head_bodies_fts WHERE rowid = ?1")
                .map_err(backend)?
                .execute(params![id])
                .map_err(backend)?;
        }
        Ok(id)
    }

    /// (Re)index `body` as `symbol_id`'s live body for `ref_name` (O(log n)).
    fn put_body_row(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        symbol_id: &str,
        body: &str,
    ) -> Result<(), StoreError> {
        let id = match Self::drop_body_row(tx, ref_name, symbol_id)? {
            Some(id) => id,
            None => tx
                .prepare_cached(
                    "INSERT INTO head_bodies_fts_ids(ref_name, symbol_id) VALUES (?1, ?2) RETURNING id",
                )
                .map_err(backend)?
                .query_row(params![ref_name, symbol_id], |r| r.get(0))
                .map_err(backend)?,
        };
        tx.prepare_cached("INSERT INTO head_bodies_fts(rowid, body) VALUES (?1, ?2)")
            .map_err(backend)?
            .execute(params![id, body])
            .map_err(backend)?;
        Ok(())
    }

    fn mark_body_fts_synced(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        snapshot_id: &str,
    ) -> Result<(), StoreError> {
        tx.execute(
            "INSERT INTO head_bodies_fts_synced(ref_name, snapshot_id) VALUES (?1, ?2) \
             ON CONFLICT(ref_name) DO UPDATE SET snapshot_id = excluded.snapshot_id",
            params![ref_name, snapshot_id],
        )
        .map_err(backend)?;
        Ok(())
    }

    /// The snapshot `head_search_fts` (and `head_unresolved_edges`) of `ref_name` reflects.
    fn search_fts_synced_snapshot(
        conn: &Connection,
        ref_name: &str,
    ) -> Result<Option<String>, StoreError> {
        conn.query_row(
            "SELECT snapshot_id FROM head_search_fts_synced WHERE ref_name = ?1",
            params![ref_name],
            |r| r.get(0),
        )
        .optional()
        .map_err(backend)
    }

    /// Rebuild `head_search_fts` for `ref_name` unless it is already synced to `snapshot_id`.
    fn ensure_search_fts_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        snapshot_id: &str,
    ) -> Result<(), StoreError> {
        if Self::search_fts_synced_snapshot(tx, ref_name)?.as_deref() == Some(snapshot_id) {
            return Ok(());
        }
        Self::rebuild_search_fts_in_tx(tx, ref_name, snapshot_id)
    }

    /// Full O(n) rebuild of the BM25 search index (and unresolved-edge index) of `ref_name` from
    /// its already-current `head_symbols` / `head_containers` rows.
    fn rebuild_search_fts_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        snapshot_id: &str,
    ) -> Result<(), StoreError> {
        tx.execute(
            "DELETE FROM head_search_fts WHERE rowid IN \
             (SELECT id FROM head_search_fts_ids WHERE ref_name = ?1)",
            params![ref_name],
        )
        .map_err(backend)?;
        for sql in [
            "DELETE FROM head_search_fts_ids WHERE ref_name = ?1",
            "DELETE FROM head_unresolved_edges WHERE ref_name = ?1",
            "DELETE FROM head_search_fts_synced WHERE ref_name = ?1",
        ] {
            tx.execute(sql, params![ref_name]).map_err(backend)?;
        }
        let mut paths: BTreeMap<String, String> = BTreeMap::new();
        {
            let mut stmt = tx
                .prepare("SELECT container_id, path_meta FROM head_containers WHERE ref_name = ?1")
                .map_err(backend)?;
            let rows = stmt
                .query_map(params![ref_name], |r| Ok((r.get(0)?, r.get(1)?)))
                .map_err(backend)?;
            for row in rows {
                let (cid, path): (String, String) = row.map_err(backend)?;
                paths.insert(cid, path);
            }
        }
        {
            let mut sel = tx
                .prepare(
                    "SELECT b.payload FROM head_symbols s \
                     JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                     WHERE s.ref_name = ?1 AND s.alive = 1",
                )
                .map_err(backend)?;
            let mut rows = sel.query(params![ref_name]).map_err(backend)?;
            while let Some(row) = rows.next().map_err(backend)? {
                let bytes: Vec<u8> = row.get(0).map_err(backend)?;
                let sv = decode_blob::<SymbolVersion>(&bytes)?;
                let path = paths.get(&sv.container_id).map_or("", String::as_str);
                Self::insert_search_row(tx, ref_name, &sv, path)?;
            }
        }
        Self::mark_search_fts_synced(tx, ref_name, snapshot_id)
    }

    fn mark_search_fts_synced(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        snapshot_id: &str,
    ) -> Result<(), StoreError> {
        tx.execute(
            "INSERT INTO head_search_fts_synced(ref_name, snapshot_id) VALUES (?1, ?2) \
             ON CONFLICT(ref_name) DO UPDATE SET snapshot_id = excluded.snapshot_id",
            params![ref_name, snapshot_id],
        )
        .map_err(backend)?;
        Ok(())
    }

    /// Remove `symbol_id`'s search row + unresolved edges of `ref_name` (if any).
    fn drop_search_row(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        symbol_id: &str,
    ) -> Result<(), StoreError> {
        let id: Option<i64> = tx
            .prepare_cached(
                "SELECT id FROM head_search_fts_ids WHERE ref_name = ?1 AND symbol_id = ?2",
            )
            .map_err(backend)?
            .query_row(params![ref_name, symbol_id], |r| r.get(0))
            .optional()
            .map_err(backend)?;
        if let Some(id) = id {
            tx.prepare_cached("DELETE FROM head_search_fts WHERE rowid = ?1")
                .map_err(backend)?
                .execute(params![id])
                .map_err(backend)?;
            tx.prepare_cached("DELETE FROM head_search_fts_ids WHERE id = ?1")
                .map_err(backend)?
                .execute(params![id])
                .map_err(backend)?;
        }
        tx.prepare_cached("DELETE FROM head_unresolved_edges WHERE ref_name = ?1 AND from_id = ?2")
            .map_err(backend)?
            .execute(params![ref_name, symbol_id])
            .map_err(backend)?;
        Ok(())
    }

    /// (Re)index live `sv` (in a container at `path`) for `ref_name`: O(log n).
    fn put_search_row(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        sv: &SymbolVersion,
        path: &str,
    ) -> Result<(), StoreError> {
        Self::drop_search_row(tx, ref_name, &sv.symbol_id)?;
        Self::insert_search_row(tx, ref_name, sv, path)
    }

    /// Index live `sv` for `ref_name`, which must have NO row yet (bulk rebuild path).
    fn insert_search_row(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        sv: &SymbolVersion,
        path: &str,
    ) -> Result<(), StoreError> {
        let id: i64 = tx
            .prepare_cached(
                "INSERT INTO head_search_fts_ids(ref_name, symbol_id, container_id, kind) \
                 VALUES (?1, ?2, ?3, ?4) RETURNING id",
            )
            .map_err(backend)?
            .query_row(
                params![ref_name, sv.symbol_id, sv.container_id, sv.kind],
                |r| r.get(0),
            )
            .map_err(backend)?;
        let [name, path_toks, contract, doc] = sace_engine::search::symbol_columns(sv, path);
        tx.prepare_cached(
            "INSERT INTO head_search_fts(rowid, name_tokens, path_tokens, contract_tokens, doc_tokens) \
             VALUES (?1, ?2, ?3, ?4, ?5)",
        )
        .map_err(backend)?
        .execute(params![id, name, path_toks, contract, doc])
        .map_err(backend)?;
        let mut ins = tx
            .prepare_cached(
                "INSERT OR IGNORE INTO head_unresolved_edges(ref_name, from_id, to_name) VALUES (?1, ?2, ?3)",
            )
            .map_err(backend)?;
        for e in sv.refs.iter().filter(|e| e.kind == EdgeKind::Unresolved) {
            ins.execute(params![ref_name, sv.symbol_id, e.to])
                .map_err(backend)?;
        }
        Ok(())
    }

    /// Lease a read connection whose WAL snapshot has `snapshot_id` served by a HEAD index whose
    /// (base) search index is current, and return it with that index. The check and the caller's
    /// `head_*` queries share the lease's read transaction, so a concurrent commit cannot move
    /// HEAD in between. A stale index (database written by an older build) is backfilled on the
    /// writer connection with the lease released, then re-checked. `None`: a historical snapshot
    /// (or HEAD moved on during the backfill), which the caller ranks in memory.
    fn leased_head_idx(
        &self,
        snapshot_id: &str,
    ) -> Result<Option<(ReadConn<'_>, HeadIdx)>, StoreError> {
        for _ in 0..2 {
            let conn = self.read_conn();
            let Some(idx) = Self::head_idx(&conn, snapshot_id)? else {
                return Ok(None);
            };
            // An overlay's own search rows are always current; its base must be too.
            let base_snapshot = match idx.ov {
                None => snapshot_id.to_string(),
                Some(_) => match Self::index_snapshot(&conn, &idx.key)? {
                    Some(sid) => sid,
                    None => return Ok(None),
                },
            };
            if Self::search_fts_synced_snapshot(&conn, &idx.key)?.as_deref()
                == Some(base_snapshot.as_str())
            {
                return Ok(Some((conn, idx)));
            }
            drop(conn);
            self.backfill_search_fts(&base_snapshot)?;
        }
        Ok(None)
    }

    /// [`Self::leased_head_idx`] for callers that scan ONE whole materialized index by key
    /// (`graph_health`): an overlay HEAD (#77) yields `None`, so they take their exact
    /// snapshot fallback instead of reading the base index alone.
    fn leased_search_ref(
        &self,
        snapshot_id: &str,
    ) -> Result<Option<(ReadConn<'_>, String)>, StoreError> {
        Ok(self
            .leased_head_idx(snapshot_id)?
            .and_then(|(conn, idx)| idx.ov.is_none().then_some((conn, idx.key))))
    }

    /// Lazy backfill of the search index of the ref synced to `snapshot_id`. `IMMEDIATE` takes
    /// the write lock up front and the sync state is re-read under it, so concurrent backfills
    /// (threads or processes) neither hit `SQLITE_BUSY` on a read->write upgrade nor rebuild twice.
    fn backfill_search_fts(&self, snapshot_id: &str) -> Result<(), StoreError> {
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
            .map_err(backend)?;
        if let Some(ref_name) = Self::find_synced_head_ref(&tx, snapshot_id)
            && Self::search_fts_synced_snapshot(&tx, &ref_name)?.as_deref() != Some(snapshot_id)
        {
            Self::rebuild_search_fts_in_tx(&tx, &ref_name, snapshot_id)?;
        }
        tx.commit().map_err(backend)
    }

    /// `(display_name, namespace, container_id, alive)` of ONE symbol at ANY snapshot.
    fn resolve_sym_meta(
        conn: &Connection,
        snapshot_id: &str,
        symbol_id: &str,
    ) -> Result<Option<(String, String, String, bool)>, StoreError> {
        let row = |r: &rusqlite::Row<'_>| -> rusqlite::Result<(String, String, String, bool)> {
            Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get::<_, i64>(3)? != 0))
        };
        if let Some(idx) = Self::head_idx(conn, snapshot_id)? {
            let key = Self::row_key(conn, &idx, MASK_SYM, symbol_id)?;
            return conn
                .query_row(
                    "SELECT display_name, namespace, container_id, alive FROM head_symbols \
                     WHERE ref_name = ?1 AND symbol_id = ?2",
                    params![key, symbol_id],
                    row,
                )
                .optional()
                .map_err(backend);
        }
        let chain = Self::delta_chain(conn, snapshot_id)?;
        let (base_id, deltas) = chain
            .split_last()
            .ok_or_else(|| StoreError::SnapshotNotFound(snapshot_id.to_string()))?;
        let mut d_stmt = conn
            .prepare_cached(
                "SELECT display_name, namespace, container_id, alive FROM snapshot_sym_deltas \
                 WHERE snapshot_id = ?1 AND symbol_id = ?2",
            )
            .map_err(backend)?;
        for d_sid in deltas {
            if let Some(m) = d_stmt
                .query_row(params![d_sid, symbol_id], row)
                .optional()
                .map_err(backend)?
            {
                return Ok(Some(m));
            }
        }
        conn.query_row(
            "SELECT display_name, namespace, container_id, alive FROM snapshot_symbols \
             WHERE snapshot_id = ?1 AND symbol_id = ?2",
            params![base_id, symbol_id],
            row,
        )
        .optional()
        .map_err(backend)
    }

    /// Incrementally update `head_*` tables for ONLY the `k` changed symbols/containers (O(k), < 1 ms!).
    #[expect(
        clippy::too_many_arguments,
        reason = "one argument per delta component, mirroring `DeltaCommit`"
    )]
    fn apply_delta_to_head_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        parent_snapshot_id: &str,
        new_snapshot_id: &str,
        delta_symbols: &BTreeMap<SymbolId, SymbolVersion>,
        delta_containers: &BTreeMap<ContainerId, Container>,
        deleted_containers: &BTreeSet<ContainerId>,
        blob_keys: &BTreeMap<SymbolId, String>,
    ) -> Result<(), StoreError> {
        // The body index moves in O(k) only from the exact parent it reflects; otherwise (legacy
        // DB, or an index left behind by an older build) it is rebuilt once below.
        let body_incremental =
            Self::body_fts_synced_snapshot(tx, ref_name)?.as_deref() == Some(parent_snapshot_id);
        let search_incremental =
            Self::search_fts_synced_snapshot(tx, ref_name)?.as_deref() == Some(parent_snapshot_id);
        // Containers whose path changes in this delta: their untouched members' `path_tokens`
        // must be re-indexed too (captured before `head_containers` moves).
        let mut path_changed: BTreeSet<&ContainerId> = BTreeSet::new();
        if search_incremental {
            let mut old_path = tx
                .prepare_cached(
                    "SELECT path_meta FROM head_containers WHERE ref_name = ?1 AND container_id = ?2",
                )
                .map_err(backend)?;
            for (cid, ctr) in delta_containers {
                let old: Option<String> = old_path
                    .query_row(params![ref_name, cid], |r| r.get(0))
                    .optional()
                    .map_err(backend)?;
                if old.is_some_and(|p| p != ctr.path_meta) {
                    path_changed.insert(cid);
                }
            }
        }
        {
            let mut up_sym = tx
                .prepare_cached(
                    "INSERT INTO head_symbols(ref_name, symbol_id, version_hash, display_name, namespace, container_id, alive) \
                     VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7) \
                     ON CONFLICT(ref_name, symbol_id) DO UPDATE SET \
                       version_hash = excluded.version_hash, \
                       display_name = excluded.display_name, \
                       namespace = excluded.namespace, \
                       container_id = excluded.container_id, \
                       alive = excluded.alive",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut del_edge = tx
                .prepare_cached("DELETE FROM head_edges WHERE ref_name = ?1 AND from_id = ?2")
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut ins_edge = tx
                .prepare_cached(
                    "INSERT OR IGNORE INTO head_edges(ref_name, from_id, to_id) VALUES (?1, ?2, ?3)",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut del_fts = tx
                .prepare_cached(
                    "DELETE FROM head_symbols_fts WHERE ref_name = ?1 AND symbol_id = ?2",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut ins_fts = tx
                .prepare_cached(
                    "INSERT INTO head_symbols_fts(ref_name, symbol_id, display_name) VALUES (?1, ?2, ?3)",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

            for (sym_id, sv) in delta_symbols {
                let key = blob_keys.get(sym_id).unwrap_or(&sv.version_hash);
                if body_incremental {
                    if sv.alive {
                        Self::put_body_row(tx, ref_name, sym_id, &sv.body)?;
                    } else if Self::drop_body_row(tx, ref_name, sym_id)?.is_some() {
                        tx.prepare_cached(
                            "DELETE FROM head_bodies_fts_ids WHERE ref_name = ?1 AND symbol_id = ?2",
                        )
                        .map_err(backend)?
                        .execute(params![ref_name, sym_id])
                        .map_err(backend)?;
                    }
                }
                up_sym
                    .execute(params![
                        ref_name,
                        sym_id,
                        key,
                        sv.display_name,
                        sv.namespace,
                        sv.container_id,
                        i64::from(sv.alive)
                    ])
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

                del_edge
                    .execute(params![ref_name, sym_id])
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
                del_fts
                    .execute(params![ref_name, sym_id])
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

                if sv.alive {
                    ins_fts
                        .execute(params![ref_name, sym_id, sv.display_name])
                        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
                    for e in &sv.refs {
                        if e.kind != EdgeKind::Unresolved {
                            let _ = ins_edge.execute(params![ref_name, sym_id, e.to]);
                        }
                    }
                    if let Some(pid) = &sv.parent_id {
                        let _ = ins_edge.execute(params![ref_name, sym_id, pid]);
                    }
                }
            }

            let mut up_ctr = tx
                .prepare_cached(
                    "INSERT INTO head_containers(ref_name, container_id, container_hash, path_meta) \
                     VALUES (?1, ?2, ?3, ?4) \
                     ON CONFLICT(ref_name, container_id) DO UPDATE SET \
                       container_hash = excluded.container_hash, \
                       path_meta = excluded.path_meta",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            for (ctr_id, ctr) in delta_containers {
                up_ctr
                    .execute(params![ref_name, ctr_id, ctr.container_hash, ctr.path_meta])
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            }
            let mut del_ctr = tx
                .prepare_cached(
                    "DELETE FROM head_containers WHERE ref_name = ?1 AND container_id = ?2",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            for ctr_id in deleted_containers {
                del_ctr
                    .execute(params![ref_name, ctr_id])
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            }
        }

        tx.execute(
            "INSERT INTO head_refs_synced(ref_name, snapshot_id) VALUES (?1, ?2) \
             ON CONFLICT(ref_name) DO UPDATE SET snapshot_id = excluded.snapshot_id",
            params![ref_name, new_snapshot_id],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        if body_incremental {
            Self::mark_body_fts_synced(tx, ref_name, new_snapshot_id)?;
        } else {
            Self::rebuild_body_fts_in_tx(tx, ref_name, new_snapshot_id)?;
        }
        if search_incremental {
            Self::apply_delta_to_search_in_tx(tx, ref_name, delta_symbols, &path_changed)?;
            Self::mark_search_fts_synced(tx, ref_name, new_snapshot_id)
        } else {
            Self::rebuild_search_fts_in_tx(tx, ref_name, new_snapshot_id)
        }
    }

    /// O(k) maintenance of `head_search_fts` after `head_symbols` / `head_containers` moved to
    /// the new snapshot: re-index every delta symbol, plus the untouched members of containers
    /// whose path changed.
    fn apply_delta_to_search_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ref_name: &str,
        delta_symbols: &BTreeMap<SymbolId, SymbolVersion>,
        path_changed: &BTreeSet<&ContainerId>,
    ) -> Result<(), StoreError> {
        let mut paths: BTreeMap<String, String> = BTreeMap::new();
        let mut path_of = |cid: &str| -> Result<String, StoreError> {
            if let Some(p) = paths.get(cid) {
                return Ok(p.clone());
            }
            let p: String = tx
                .prepare_cached(
                    "SELECT path_meta FROM head_containers WHERE ref_name = ?1 AND container_id = ?2",
                )
                .map_err(backend)?
                .query_row(params![ref_name, cid], |r| r.get(0))
                .optional()
                .map_err(backend)?
                .unwrap_or_default();
            paths.insert(cid.to_string(), p.clone());
            Ok(p)
        };
        for (sym_id, sv) in delta_symbols {
            if sv.alive {
                let path = path_of(&sv.container_id)?;
                Self::put_search_row(tx, ref_name, sv, &path)?;
            } else {
                Self::drop_search_row(tx, ref_name, sym_id)?;
            }
        }
        for cid in path_changed {
            let members: Vec<String> = {
                let mut stmt = tx
                    .prepare_cached(
                        "SELECT symbol_id FROM head_search_fts_ids WHERE ref_name = ?1 AND container_id = ?2",
                    )
                    .map_err(backend)?;
                stmt.query_map(params![ref_name, cid], |r| r.get(0))
                    .map_err(backend)?
                    .collect::<Result<_, _>>()
                    .map_err(backend)?
            };
            let path = path_of(cid)?;
            for sid in members {
                if delta_symbols.contains_key(&sid) {
                    continue;
                }
                let vh: Option<String> = tx
                    .prepare_cached(
                        "SELECT version_hash FROM head_symbols WHERE ref_name = ?1 AND symbol_id = ?2 AND alive = 1",
                    )
                    .map_err(backend)?
                    .query_row(params![ref_name, sid], |r| r.get(0))
                    .optional()
                    .map_err(backend)?;
                if let Some(vh) = vh {
                    let sv = Self::load_sym_blob(tx, &vh)?;
                    Self::put_search_row(tx, ref_name, &sv, &path)?;
                }
            }
        }
        Ok(())
    }

    /// Rebuild the `symbol_id -> version_hash` / `container_id -> container_hash` manifest of a
    /// snapshot from its delta chain `order` (base first, then deltas oldest -> newest), reading the
    /// indexed `snapshot_symbols` / `snapshot_containers` (base) and `snapshot_sym_deltas` /
    /// `snapshot_ctr_deltas` (delta) rows. Legacy JSON manifests (older builds) are merged first.
    fn manifest_from_index(
        conn: &Connection,
        order: &[&str],
    ) -> Result<SnapshotManifest, StoreError> {
        let sql_err = |e: rusqlite::Error| StoreError::SnapshotNotFound(e.to_string());
        let mut sym_hashes: BTreeMap<SymbolId, VersionHash> = BTreeMap::new();
        let mut ctr_hashes: BTreeMap<ContainerId, String> = BTreeMap::new();
        let mut legacy = conn
            .prepare_cached("SELECT sym_hashes, ctr_hashes FROM snapshots WHERE snapshot_id = ?1")
            .map_err(sql_err)?;
        for (pos, sid) in order.iter().enumerate() {
            let (sj, cj): (String, String) = legacy
                .query_row(params![sid], |r| Ok((r.get(0)?, r.get(1)?)))
                .map_err(|_| StoreError::SnapshotNotFound(sid.to_string()))?;
            merge_legacy_manifest(&sj, &mut sym_hashes)?;
            merge_legacy_manifest(&cj, &mut ctr_hashes)?;

            let (sym_sql, ctr_sql) = if pos == 0 {
                (
                    "SELECT symbol_id, version_hash FROM snapshot_symbols WHERE snapshot_id = ?1",
                    "SELECT container_id, container_hash FROM snapshot_containers WHERE snapshot_id = ?1",
                )
            } else {
                (
                    "SELECT symbol_id, version_hash FROM snapshot_sym_deltas WHERE snapshot_id = ?1",
                    "SELECT container_id, container_hash FROM snapshot_ctr_deltas WHERE snapshot_id = ?1",
                )
            };
            let mut stmt = conn.prepare_cached(sym_sql).map_err(sql_err)?;
            let rows = stmt
                .query_map(params![sid], |r| {
                    Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?))
                })
                .map_err(sql_err)?;
            for row in rows {
                let (k, v) = row.map_err(sql_err)?;
                sym_hashes.insert(k, v);
            }
            let mut stmt = conn.prepare_cached(ctr_sql).map_err(sql_err)?;
            let rows = stmt
                .query_map(params![sid], |r| {
                    Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?))
                })
                .map_err(sql_err)?;
            for row in rows {
                let (k, v) = row.map_err(sql_err)?;
                if v == CTR_TOMBSTONE {
                    ctr_hashes.remove(&k);
                } else {
                    ctr_hashes.insert(k, v);
                }
            }
        }
        Ok((sym_hashes, ctr_hashes))
    }

    /// Every blob hash referenced by a surviving snapshot (base rows, delta rows, legacy manifests).
    fn live_blob_hashes(conn: &Connection) -> (BTreeSet<String>, BTreeSet<String>) {
        let collect = |sql: &str, out: &mut BTreeSet<String>| {
            if let Ok(mut stmt) = conn.prepare(sql)
                && let Ok(rows) = stmt.query_map([], |r| r.get::<_, String>(0))
            {
                out.extend(rows.flatten());
            }
        };
        let mut live_sym = BTreeSet::new();
        let mut live_ctr = BTreeSet::new();
        collect(
            "SELECT version_hash FROM snapshot_symbols WHERE snapshot_id IN (SELECT snapshot_id FROM snapshots) \
             UNION SELECT version_hash FROM snapshot_sym_deltas WHERE snapshot_id IN (SELECT snapshot_id FROM snapshots)",
            &mut live_sym,
        );
        collect(
            "SELECT container_hash FROM snapshot_containers WHERE snapshot_id IN (SELECT snapshot_id FROM snapshots) \
             UNION SELECT container_hash FROM snapshot_ctr_deltas WHERE snapshot_id IN (SELECT snapshot_id FROM snapshots)",
            &mut live_ctr,
        );
        if let Ok(mut stmt) = conn.prepare(
            "SELECT sym_hashes, ctr_hashes FROM snapshots WHERE sym_hashes != ?1 OR ctr_hashes != ?1",
        ) && let Ok(rows) = stmt.query_map(params![EMPTY_MANIFEST], |r| {
            Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?))
        }) {
            for (sj, cj) in rows.flatten() {
                let mut m = BTreeMap::new();
                if merge_legacy_manifest(&sj, &mut m).is_ok() {
                    live_sym.extend(m.into_values());
                }
                let mut m = BTreeMap::new();
                if merge_legacy_manifest(&cj, &mut m).is_ok() {
                    live_ctr.extend(m.into_values());
                }
            }
        }
        (live_sym, live_ctr)
    }

    /// Case-insensitive display-name substring search at ANY snapshot, with `filter.kind` /
    /// `filter.path_prefix` applied BEFORE `filter.limit` (results in `symbol_id` order).
    fn search_exact(
        &self,
        snapshot_id: &str,
        query: &str,
        filter: &SearchFilter,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        let limit = filter.limit;
        if limit == 0 {
            return Ok(Vec::new());
        }
        let filtered = filter.kind.is_some() || filter.path_prefix.is_some();
        // Rows are decoded lazily; with filters the SQL LIMIT is lifted and applied in Rust.
        let sql_lim = if filtered { i64::MAX } else { sql_limit(limit) };
        let conn = self.read_conn();
        let mut paths: BTreeMap<String, String> = BTreeMap::new();
        let mut path_ok = |conn: &Connection, sv: &SymbolVersion| -> Result<bool, StoreError> {
            if !filtered {
                return Ok(true);
            }
            if !paths.contains_key(&sv.container_id) {
                let p = Self::resolve_ctr_hash(conn, snapshot_id, &sv.container_id)?
                    .map(|ch| Self::load_ctr_blob(conn, &ch).map(|c| c.path_meta))
                    .transpose()?
                    .unwrap_or_default();
                paths.insert(sv.container_id.clone(), p);
            }
            Ok(filter.accepts(sv, paths.get(&sv.container_id).map_or("", String::as_str)))
        };
        let like = format!(
            "%{}%",
            query
                .replace('\\', "\\\\")
                .replace('%', "\\%")
                .replace('_', "\\_")
        );
        let trigram =
            (query.chars().count() >= 3).then(|| format!("\"{}\"", query.replace('"', "\"\"")));
        if let Some(idx) = Self::head_idx(&conn, snapshot_id)? {
            // Sub-millisecond SQLite FTS5 trigram index for queries >= 3 chars, else LIKE.
            let (sql, pattern) = if let Some(pattern) = &trigram {
                (
                    "SELECT b.payload FROM head_symbols_fts f \
                     CROSS JOIN head_symbols s ON s.ref_name = f.ref_name AND s.symbol_id = f.symbol_id \
                     CROSS JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                     WHERE f.ref_name = ?1 AND f.display_name MATCH ?2 AND s.alive = 1 \
                     ORDER BY s.symbol_id ASC LIMIT ?3",
                    pattern,
                )
            } else {
                (
                    "SELECT b.payload FROM head_symbols s \
                     JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                     WHERE s.ref_name = ?1 AND s.alive = 1 AND s.display_name LIKE ?2 ESCAPE '\\' \
                     ORDER BY s.symbol_id ASC LIMIT ?3",
                    &like,
                )
            };
            let masked = Self::masked_ids(&conn, &idx, MASK_SYM)?;
            let mut stmt = conn.prepare_cached(sql).map_err(backend)?;
            let ov_rows: Vec<SymbolVersion> = match idx.ov.as_deref() {
                Some(ov) => Self::decoded_rows(&mut stmt, params![ov, pattern, sql_lim])?,
                None => Vec::new(),
            };
            // The base LIMIT may count rows the overlay masks: over-fetch by that many.
            let base_lim = if filtered {
                sql_lim
            } else {
                sql_limit(limit.saturating_add(masked.len()))
            };
            let mut rows = stmt
                .query(params![idx.key, pattern, base_lim])
                .map_err(backend)?;
            let mut out = Vec::new();
            Self::merge_layers(
                || Self::next_decoded(&mut rows),
                ov_rows,
                Self::sym_id_of,
                &masked,
                |sv| {
                    if path_ok(&conn, &sv)? {
                        out.push(sv);
                    }
                    Ok(out.len() < limit)
                },
            )?;
            return Ok(out);
        }

        let q = query.to_lowercase();
        if let Some(pattern) = &trigram
            && let Some((key, chain, depth)) = Self::indexed_descendant(&conn, snapshot_id, false)?
        {
            let ids = Self::historical_symbol_candidates(
                &conn,
                "SELECT symbol_id FROM head_symbols_fts WHERE display_name MATCH ?1 AND ref_name = ?2",
                &key,
                pattern,
                &chain[..depth],
            )?;
            let mut out = Vec::new();
            for sid in ids {
                if let Some(vh) = Self::resolve_sym_hash_on_chain(&conn, &chain[depth..], &sid)?
                    && let Ok(sv) = Self::load_sym_blob(&conn, &vh)
                    && sv.alive
                    && sv.display_name.to_lowercase().contains(&q)
                    && path_ok(&conn, &sv)?
                {
                    out.push(sv);
                    if out.len() == limit {
                        break;
                    }
                }
            }
            return Ok(out);
        }

        // No indexed descendant: gather candidate IDs from structural metadata in each layer.
        let chain = Self::delta_chain(&conn, snapshot_id)?;
        let (base_id, deltas) = chain
            .split_last()
            .ok_or_else(|| StoreError::SnapshotNotFound(snapshot_id.to_string()))?;
        let mut ids: BTreeSet<String> = BTreeSet::new();
        {
            let mut stmt = conn
                .prepare_cached(
                    "SELECT symbol_id FROM snapshot_symbols \
                     WHERE snapshot_id = ?1 AND alive = 1 AND display_name LIKE ?2 ESCAPE '\\'",
                )
                .map_err(backend)?;
            ids.extend(
                stmt.query_map(params![base_id, like], |r| r.get::<_, String>(0))
                    .map_err(backend)?
                    .flatten(),
            );
            let mut d_stmt = conn
                .prepare_cached(
                    "SELECT symbol_id FROM snapshot_sym_deltas \
                     WHERE snapshot_id = ?1 AND display_name LIKE ?2 ESCAPE '\\'",
                )
                .map_err(backend)?;
            for d in deltas {
                ids.extend(
                    d_stmt
                        .query_map(params![d, like], |r| r.get::<_, String>(0))
                        .map_err(backend)?
                        .flatten(),
                );
            }
        }
        let mut out = Vec::new();
        for sid in ids {
            if out.len() >= limit {
                break;
            }
            if let Some(vh) = Self::resolve_sym_hash_on_chain(&conn, &chain, &sid)?
                && let Ok(sv) = Self::load_sym_blob(&conn, &vh)
                && sv.alive
                && sv.display_name.to_lowercase().contains(&q)
                && path_ok(&conn, &sv)?
            {
                out.push(sv);
            }
        }
        Ok(out)
    }

    fn prefix_upper_bound(prefix: &str) -> Option<String> {
        for (index, ch) in prefix.char_indices().rev() {
            let next = u32::from(ch) + 1;
            if let Some(next) = char::from_u32(if next == 0xD800 { 0xE000 } else { next }) {
                let mut upper = prefix[..index].to_string();
                upper.push(next);
                return Some(upper);
            }
        }
        None
    }
}

/// Where `prune_head_indexes_in_tx` collapses pre-#74 per-ref copies of one materialized index
/// at a snapshot some ref's HEAD is still at (unreferenced snapshots are always collapsed).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Dedupe<'a> {
    /// Every snapshot (`gc_sweep`).
    Everywhere,
    /// Only the snapshot a ref just left (moved or deleted), as before #77.
    At(&'a str),
    /// Nowhere.
    Nowhere,
}

/// The HEAD index serving reads of one snapshot (#77): the materialized `head_*` index `key`, or
/// the overlay `ov` layered over the materialized base index `key`. An overlay's rows live in the
/// same `head_*` tables under its own key; `head_overlay_masks` lists the base ids it hides.
#[derive(Debug, Clone, PartialEq, Eq)]
struct HeadIdx {
    /// Materialized index key (`head_refs_synced.ref_name`): the HEAD itself, or the base.
    key: String,
    /// Overlay key (`head_overlays.ov_key`); `None` for a materialized HEAD.
    ov: Option<String>,
}

/// Overlay HEAD indexes (#77): resolution, merged reads and O(k) maintenance.
///
/// Invariants (kept inside every write transaction):
/// - an overlay's base is a materialized index; overlays never stack;
/// - every row an overlay holds under its key is masked, and a masked id without a row is absent;
/// - every overlay symbol's container is masked too (copied from the base when unchanged), so
///   per-key joins of `head_search_fts_ids` / `head_symbols` with `head_containers` stay exact;
/// - when an overlay's path (or existence) of a container differs from the base's, every base
///   member of that container is masked, so unmasked base rows never meet a stale path;
/// - before a base index advances, each overlay over it adopts the pre-images of the rows the
///   delta overwrites (`rebase_overlays_in_tx`), so it keeps reading its own snapshot.
impl SqliteStore {
    /// The index serving HEAD reads of `snapshot_id`: a materialized one when there is one, else an
    /// overlay over a materialized base (`None`: a historical snapshot).
    fn head_idx(conn: &Connection, snapshot_id: &str) -> Result<Option<HeadIdx>, StoreError> {
        if let Some(key) = Self::find_synced_head_ref(conn, snapshot_id) {
            return Ok(Some(HeadIdx { key, ov: None }));
        }
        conn.prepare_cached(
            "SELECT o.ov_key, o.base_key FROM head_overlays o \
             JOIN head_refs_synced h ON h.ref_name = o.base_key \
             WHERE o.snapshot_id = ?1 ORDER BY o.ov_key LIMIT 1",
        )
        .map_err(backend)?
        .query_row(params![snapshot_id], |r| {
            Ok(HeadIdx {
                key: r.get(1)?,
                ov: Some(r.get(0)?),
            })
        })
        .optional()
        .map_err(backend)
    }

    /// The snapshot materialized index `key` is synced to.
    fn index_snapshot(conn: &Connection, key: &str) -> Result<Option<SnapshotId>, StoreError> {
        conn.prepare_cached("SELECT snapshot_id FROM head_refs_synced WHERE ref_name = ?1")
            .map_err(backend)?
            .query_row(params![key], |r| r.get(0))
            .optional()
            .map_err(backend)
    }

    /// Whether overlay `ov` hides the base row of `id` (mask `kind`).
    fn is_masked(conn: &Connection, ov: &str, kind: i64, id: &str) -> Result<bool, StoreError> {
        conn.prepare_cached(
            "SELECT 1 FROM head_overlay_masks WHERE ov_key = ?1 AND kind = ?2 AND id = ?3",
        )
        .map_err(backend)?
        .exists(params![ov, kind, id])
        .map_err(backend)
    }

    /// Whether `idx` is an overlay hiding the base row of `id` (mask `kind`).
    fn hides(conn: &Connection, idx: &HeadIdx, kind: i64, id: &str) -> Result<bool, StoreError> {
        match idx.ov.as_deref() {
            Some(ov) => Self::is_masked(conn, ov, kind, id),
            None => Ok(false),
        }
    }

    /// The key holding the HEAD row of `id` (mask `kind`) at `idx`: the overlay when it masks
    /// `id` (no row there means absent), else the base.
    fn row_key<'a>(
        conn: &Connection,
        idx: &'a HeadIdx,
        kind: i64,
        id: &str,
    ) -> Result<&'a str, StoreError> {
        match idx.ov.as_deref() {
            Some(ov) if Self::is_masked(conn, ov, kind, id)? => Ok(ov),
            _ => Ok(&idx.key),
        }
    }

    /// Every id of mask `kind` the overlay of `idx` hides (empty for a materialized HEAD).
    fn masked_ids(
        conn: &Connection,
        idx: &HeadIdx,
        kind: i64,
    ) -> Result<BTreeSet<String>, StoreError> {
        let Some(ov) = idx.ov.as_deref() else {
            return Ok(BTreeSet::new());
        };
        let mut stmt = conn
            .prepare_cached("SELECT id FROM head_overlay_masks WHERE ov_key = ?1 AND kind = ?2")
            .map_err(backend)?;
        let rows = stmt
            .query_map(params![ov, kind], |r| r.get(0))
            .map_err(backend)?;
        rows.collect::<Result<_, _>>().map_err(backend)
    }

    fn sym_id_of(sv: &SymbolVersion) -> &str {
        &sv.symbol_id
    }

    fn ctr_id_of(ctr: &Container) -> &str {
        &ctr.container_id
    }

    /// The next row of `rows` whose column 0 decodes as a `T` blob (undecodable rows skipped).
    fn next_decoded<T: DeserializeOwned>(
        rows: &mut rusqlite::Rows<'_>,
    ) -> Result<Option<T>, StoreError> {
        while let Some(row) = rows.next().map_err(backend)? {
            let bytes: Vec<u8> = row.get(0).map_err(backend)?;
            if let Ok(value) = decode_blob::<T>(&bytes) {
                return Ok(Some(value));
            }
        }
        Ok(None)
    }

    /// The next row of `rows` with column 0 decoded as a symbol blob (a corrupt blob is an error).
    fn next_blob_strict(
        rows: &mut rusqlite::Rows<'_>,
    ) -> Result<Option<SymbolVersion>, StoreError> {
        match rows.next().map_err(backend)? {
            Some(row) => {
                let bytes: Vec<u8> = row.get(0).map_err(backend)?;
                decode_blob(&bytes).map(Some)
            }
            None => Ok(None),
        }
    }

    /// Every row of `stmt` (run with `params`) whose column 0 decodes as a `T` blob.
    fn decoded_rows<T: DeserializeOwned>(
        stmt: &mut rusqlite::Statement<'_>,
        params: impl rusqlite::Params,
    ) -> Result<Vec<T>, StoreError> {
        let mut rows = stmt.query(params).map_err(backend)?;
        let mut out = Vec::new();
        while let Some(value) = Self::next_decoded(&mut rows)? {
            out.push(value);
        }
        Ok(out)
    }

    /// Feed `sink` the rows of a HEAD in ascending id order: the base layer's rows (`next_base`,
    /// ascending) minus the ids in `masked`, interleaved with the overlay's own rows `ov_rows`
    /// (ascending; none for a materialized HEAD). `sink` returns `Ok(false)` to stop early.
    fn merge_layers<T>(
        mut next_base: impl FnMut() -> Result<Option<T>, StoreError>,
        ov_rows: Vec<T>,
        id_of: fn(&T) -> &str,
        masked: &BTreeSet<String>,
        mut sink: impl FnMut(T) -> Result<bool, StoreError>,
    ) -> Result<(), StoreError> {
        let mut ov_rows = ov_rows.into_iter().peekable();
        loop {
            let base = loop {
                match next_base()? {
                    Some(row) if masked.contains(id_of(&row)) => {}
                    other => break other,
                }
            };
            let Some(base) = base else {
                break;
            };
            while let Some(row) = ov_rows.next_if(|o| id_of(o) < id_of(&base)) {
                if !sink(row)? {
                    return Ok(());
                }
            }
            if !sink(base)? {
                return Ok(());
            }
        }
        for row in ov_rows {
            if !sink(row)? {
                return Ok(());
            }
        }
        Ok(())
    }

    /// Live symbols with a resolved edge (or `parent_id`) to `target` at `idx`'s HEAD.
    fn head_callers(
        conn: &Connection,
        idx: &HeadIdx,
        target: &str,
    ) -> Result<BTreeSet<SymbolId>, StoreError> {
        let mut stmt = conn
            .prepare_cached("SELECT from_id FROM head_edges WHERE ref_name = ?1 AND to_id = ?2")
            .map_err(backend)?;
        let mut layer = |key: &str| -> Result<Vec<String>, StoreError> {
            stmt.query_map(params![key, target], |r| r.get(0))
                .map_err(backend)?
                .collect::<Result<_, _>>()
                .map_err(backend)
        };
        let mut out = BTreeSet::new();
        for from in layer(&idx.key)? {
            if !Self::hides(conn, idx, MASK_SYM, &from)? {
                out.insert(from);
            }
        }
        if let Some(ov) = idx.ov.as_deref() {
            out.extend(layer(ov)?);
        }
        Ok(out)
    }

    /// Container of LIVE symbol `symbol_id` at `idx`'s HEAD.
    fn head_live_ctr_of(
        conn: &Connection,
        idx: &HeadIdx,
        symbol_id: &str,
    ) -> Result<Option<ContainerId>, StoreError> {
        let key = Self::row_key(conn, idx, MASK_SYM, symbol_id)?;
        conn.prepare_cached(
            "SELECT container_id FROM head_symbols WHERE ref_name = ?1 AND symbol_id = ?2 AND alive = 1",
        )
        .map_err(backend)?
        .query_row(params![key, symbol_id], |r| r.get(0))
        .optional()
        .map_err(backend)
    }

    /// Every ref's HEAD snapshot (one scan of `refs`).
    fn ref_head_snapshots(conn: &Connection) -> Result<BTreeSet<SnapshotId>, StoreError> {
        let mut stmt = conn
            .prepare_cached(
                "SELECT DISTINCT json_extract(c.payload, '$.snapshot_id') \
                 FROM refs r JOIN commits c ON c.commit_id = r.commit_id",
            )
            .map_err(backend)?;
        let rows = stmt
            .query_map([], |r| r.get::<_, Option<String>>(0))
            .map_err(backend)?;
        let mut out = BTreeSet::new();
        for row in rows {
            if let Some(sid) = row.map_err(backend)? {
                out.insert(sid);
            }
        }
        Ok(out)
    }

    /// Every snapshot a GC pin holds (one scan of `gc_pins`): their overlays are kept (#284).
    fn pinned_snapshots(conn: &Connection) -> Result<BTreeSet<SnapshotId>, StoreError> {
        let mut stmt = conn
            .prepare_cached("SELECT DISTINCT snapshot_id FROM gc_pins")
            .map_err(backend)?;
        let rows = stmt
            .query_map([], |r| r.get::<_, String>(0))
            .map_err(backend)?;
        rows.collect::<Result<_, _>>().map_err(backend)
    }

    /// Whether a pin other than the committing tx's own `pins` holds `snapshot_id`.
    fn foreign_pin_on(
        conn: &Connection,
        snapshot_id: &str,
        pins: CommitPins<'_>,
    ) -> Result<bool, StoreError> {
        let mut stmt = conn
            .prepare_cached("SELECT pin_id FROM gc_pins WHERE snapshot_id = ?1")
            .map_err(backend)?;
        let rows = stmt
            .query_map(params![snapshot_id], |r| r.get::<_, String>(0))
            .map_err(backend)?;
        for pin in rows {
            if !pins.owns(&pin.map_err(backend)?) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether some overlay serves `snapshot_id`.
    fn overlay_serves(conn: &Connection, snapshot_id: &str) -> Result<bool, StoreError> {
        conn.prepare_cached("SELECT 1 FROM head_overlays WHERE snapshot_id = ?1")
            .map_err(backend)?
            .exists(params![snapshot_id])
            .map_err(backend)
    }

    /// Whether overlay `ov` holds more than [`OVERLAY_MIN_MATERIALIZE_ROWS`] symbol rows AND more
    /// than `1 / OVERLAY_MATERIALIZE_DIVISOR` of its base `base`'s (the overlay-size budget).
    fn overlay_outgrew_base(conn: &Connection, ov: &str, base: &str) -> Result<bool, StoreError> {
        let mut count = conn
            .prepare_cached("SELECT COUNT(*) FROM head_symbols WHERE ref_name = ?1")
            .map_err(backend)?;
        let rows: i64 = count
            .query_row(params![ov], |r| r.get(0))
            .map_err(backend)?;
        if rows <= OVERLAY_MIN_MATERIALIZE_ROWS {
            return Ok(false);
        }
        let base_rows: i64 = count
            .query_row(params![base], |r| r.get(0))
            .map_err(backend)?;
        Ok(rows.saturating_mul(OVERLAY_MATERIALIZE_DIVISOR) > base_rows)
    }

    /// Hide `id` (mask `kind`) of the base from overlay `ov`.
    fn mask_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ov: &str,
        kind: i64,
        id: &str,
    ) -> Result<(), StoreError> {
        tx.prepare_cached(
            "INSERT OR IGNORE INTO head_overlay_masks(ov_key, kind, id) VALUES (?1, ?2, ?3)",
        )
        .map_err(backend)?
        .execute(params![ov, kind, id])
        .map_err(backend)?;
        Ok(())
    }

    /// Register (or re-point) overlay `ov` over materialized `base` as the index of `snapshot_id`.
    fn register_overlay_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ov: &str,
        base: &str,
        snapshot_id: &str,
    ) -> Result<(), StoreError> {
        tx.execute(
            "INSERT INTO head_overlays(ov_key, base_key, snapshot_id) VALUES (?1, ?2, ?3) \
             ON CONFLICT(ov_key) DO UPDATE SET base_key = excluded.base_key, \
               snapshot_id = excluded.snapshot_id",
            params![ov, base, snapshot_id],
        )
        .map_err(backend)?;
        Ok(())
    }

    /// Drop the derived rows (reverse edges, name / body / BM25 FTS rows, unresolved edges) of
    /// `symbol_id` under `key`, whose previous structural row was live iff `was_live`.
    fn clear_symbol_rows_in_tx(
        tx: &rusqlite::Transaction<'_>,
        key: &str,
        symbol_id: &str,
        was_live: bool,
    ) -> Result<(), StoreError> {
        tx.prepare_cached("DELETE FROM head_edges WHERE ref_name = ?1 AND from_id = ?2")
            .map_err(backend)?
            .execute(params![key, symbol_id])
            .map_err(backend)?;
        if was_live {
            // `ref_name` / `symbol_id` are UNINDEXED FTS5 columns: only pay for the scan when a
            // name row can exist (dead and fresh symbols have none).
            tx.prepare_cached(
                "DELETE FROM head_symbols_fts WHERE ref_name = ?1 AND symbol_id = ?2",
            )
            .map_err(backend)?
            .execute(params![key, symbol_id])
            .map_err(backend)?;
        }
        if Self::drop_body_row(tx, key, symbol_id)?.is_some() {
            tx.prepare_cached(
                "DELETE FROM head_bodies_fts_ids WHERE ref_name = ?1 AND symbol_id = ?2",
            )
            .map_err(backend)?
            .execute(params![key, symbol_id])
            .map_err(backend)?;
        }
        Self::drop_search_row(tx, key, symbol_id)
    }

    /// (Re)write every HEAD row of `sv` under `key`: the structural row (blob `blob_key`) and,
    /// when live, its reverse edges, name / body / BM25 (`path`) FTS rows and unresolved edges.
    fn put_symbol_rows_in_tx(
        tx: &rusqlite::Transaction<'_>,
        key: &str,
        sv: &SymbolVersion,
        blob_key: &str,
        path: &str,
    ) -> Result<(), StoreError> {
        let was_live: Option<bool> = tx
            .prepare_cached("SELECT alive FROM head_symbols WHERE ref_name = ?1 AND symbol_id = ?2")
            .map_err(backend)?
            .query_row(params![key, sv.symbol_id], |r| Ok(r.get::<_, i64>(0)? != 0))
            .optional()
            .map_err(backend)?;
        if let Some(was_live) = was_live {
            Self::clear_symbol_rows_in_tx(tx, key, &sv.symbol_id, was_live)?;
        }
        tx.prepare_cached(
            "INSERT INTO head_symbols(ref_name, symbol_id, version_hash, display_name, namespace, container_id, alive) \
             VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7) \
             ON CONFLICT(ref_name, symbol_id) DO UPDATE SET \
               version_hash = excluded.version_hash, \
               display_name = excluded.display_name, \
               namespace = excluded.namespace, \
               container_id = excluded.container_id, \
               alive = excluded.alive",
        )
        .map_err(backend)?
        .execute(params![
            key,
            sv.symbol_id,
            blob_key,
            sv.display_name,
            sv.namespace,
            sv.container_id,
            i64::from(sv.alive)
        ])
        .map_err(backend)?;
        if !sv.alive {
            return Ok(());
        }
        tx.prepare_cached(
            "INSERT INTO head_symbols_fts(ref_name, symbol_id, display_name) VALUES (?1, ?2, ?3)",
        )
        .map_err(backend)?
        .execute(params![key, sv.symbol_id, sv.display_name])
        .map_err(backend)?;
        let mut ins_edge = tx
            .prepare_cached(
                "INSERT OR IGNORE INTO head_edges(ref_name, from_id, to_id) VALUES (?1, ?2, ?3)",
            )
            .map_err(backend)?;
        let resolved = sv.refs.iter().filter(|e| e.kind != EdgeKind::Unresolved);
        for to in resolved.map(|e| &e.to).chain(sv.parent_id.as_ref()) {
            ins_edge
                .execute(params![key, sv.symbol_id, to])
                .map_err(backend)?;
        }
        Self::put_body_row(tx, key, &sv.symbol_id, &sv.body)?;
        Self::insert_search_row(tx, key, sv, path)
    }

    /// `path_meta` of container `cid` at the HEAD of overlay `ov` over `base` (`None`: absent).
    fn overlay_ctr_path(
        tx: &rusqlite::Transaction<'_>,
        ov: &str,
        base: &str,
        cid: &str,
    ) -> Result<Option<String>, StoreError> {
        let key = if Self::is_masked(tx, ov, MASK_CTR, cid)? {
            ov
        } else {
            base
        };
        tx.prepare_cached(
            "SELECT path_meta FROM head_containers WHERE ref_name = ?1 AND container_id = ?2",
        )
        .map_err(backend)?
        .query_row(params![key, cid], |r| r.get(0))
        .optional()
        .map_err(backend)
    }

    /// Unless `ov` already masks container `cid`, mask it and copy `base`'s current row of it
    /// (none when `base` has none, i.e. absent at `ov`'s HEAD too).
    fn adopt_base_container_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ov: &str,
        base: &str,
        cid: &str,
    ) -> Result<(), StoreError> {
        if Self::is_masked(tx, ov, MASK_CTR, cid)? {
            return Ok(());
        }
        Self::mask_in_tx(tx, ov, MASK_CTR, cid)?;
        tx.prepare_cached(
            "INSERT INTO head_containers(ref_name, container_id, container_hash, path_meta) \
             SELECT ?1, container_id, container_hash, path_meta FROM head_containers \
             WHERE ref_name = ?2 AND container_id = ?3",
        )
        .map_err(backend)?
        .execute(params![ov, base, cid])
        .map_err(backend)?;
        Ok(())
    }

    /// Unless `ov` already masks symbol `symbol_id`, mask it and copy `base`'s current record of
    /// it (with its container, see [`Self::adopt_base_container_in_tx`]); a symbol `base` lacks is
    /// left masked without a row, i.e. absent at `ov`'s HEAD.
    fn adopt_base_symbol_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ov: &str,
        base: &str,
        symbol_id: &str,
    ) -> Result<(), StoreError> {
        if Self::is_masked(tx, ov, MASK_SYM, symbol_id)? {
            return Ok(());
        }
        Self::mask_in_tx(tx, ov, MASK_SYM, symbol_id)?;
        let vh: Option<String> = tx
            .prepare_cached(
                "SELECT version_hash FROM head_symbols WHERE ref_name = ?1 AND symbol_id = ?2",
            )
            .map_err(backend)?
            .query_row(params![base, symbol_id], |r| r.get(0))
            .optional()
            .map_err(backend)?;
        let Some(vh) = vh else {
            return Ok(());
        };
        let sv = Self::load_sym_blob(tx, &vh)?;
        Self::adopt_base_container_in_tx(tx, ov, base, &sv.container_id)?;
        let path = Self::overlay_ctr_path(tx, ov, base, &sv.container_id)?.unwrap_or_default();
        Self::put_symbol_rows_in_tx(tx, ov, &sv, &vh, &path)
    }

    /// [`Self::adopt_base_symbol_in_tx`] for every symbol `base` places in container `cid`.
    fn adopt_base_members_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ov: &str,
        base: &str,
        cid: &str,
    ) -> Result<(), StoreError> {
        let members: Vec<String> = {
            let mut stmt = tx
                .prepare_cached(
                    "SELECT symbol_id FROM head_symbols WHERE ref_name = ?1 AND container_id = ?2",
                )
                .map_err(backend)?;
            stmt.query_map(params![base, cid], |r| r.get(0))
                .map_err(backend)?
                .collect::<Result<_, _>>()
                .map_err(backend)?
        };
        for symbol_id in members {
            Self::adopt_base_symbol_in_tx(tx, ov, base, &symbol_id)?;
        }
        Ok(())
    }

    /// `path_meta` of container `cid` in materialized index `key` (`None`: absent).
    fn key_ctr_path(
        tx: &rusqlite::Transaction<'_>,
        key: &str,
        cid: &str,
    ) -> Result<Option<String>, StoreError> {
        tx.prepare_cached(
            "SELECT path_meta FROM head_containers WHERE ref_name = ?1 AND container_id = ?2",
        )
        .map_err(backend)?
        .query_row(params![key, cid], |r| r.get(0))
        .optional()
        .map_err(backend)
    }

    /// Move overlay `ov` (over materialized `base`) along one delta commit in O(k), plus the
    /// members of containers whose path changes or that are deleted. Mirrors
    /// [`Self::apply_delta_to_head_in_tx`]: same rows, same path tokens.
    fn apply_delta_to_overlay_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ov: &str,
        base: &str,
        delta_symbols: &BTreeMap<SymbolId, SymbolVersion>,
        delta_containers: &BTreeMap<ContainerId, Container>,
        deleted_containers: &BTreeSet<ContainerId>,
        blob_keys: &BTreeMap<SymbolId, String>,
    ) -> Result<(), StoreError> {
        for cid in deleted_containers {
            // Untouched members keep their rows (as in a materialized index), now owned by `ov`
            // so the base's container row never answers a join for them.
            if Self::key_ctr_path(tx, base, cid)?.is_some() {
                Self::adopt_base_members_in_tx(tx, ov, base, cid)?;
            }
            Self::mask_in_tx(tx, ov, MASK_CTR, cid)?;
            tx.prepare_cached(
                "DELETE FROM head_containers WHERE ref_name = ?1 AND container_id = ?2",
            )
            .map_err(backend)?
            .execute(params![ov, cid])
            .map_err(backend)?;
        }
        for (cid, ctr) in delta_containers {
            let old_path = Self::overlay_ctr_path(tx, ov, base, cid)?;
            Self::mask_in_tx(tx, ov, MASK_CTR, cid)?;
            tx.prepare_cached(
                "INSERT INTO head_containers(ref_name, container_id, container_hash, path_meta) \
                 VALUES (?1, ?2, ?3, ?4) \
                 ON CONFLICT(ref_name, container_id) DO UPDATE SET \
                   container_hash = excluded.container_hash, \
                   path_meta = excluded.path_meta",
            )
            .map_err(backend)?
            .execute(params![ov, cid, ctr.container_hash, ctr.path_meta])
            .map_err(backend)?;
            if old_path.is_some_and(|p| p != ctr.path_meta) {
                // Re-index the path tokens of the overlay's own untouched live members.
                let members: Vec<String> = {
                    let mut stmt = tx
                        .prepare_cached(
                            "SELECT symbol_id FROM head_search_fts_ids WHERE ref_name = ?1 AND container_id = ?2",
                        )
                        .map_err(backend)?;
                    stmt.query_map(params![ov, cid], |r| r.get(0))
                        .map_err(backend)?
                        .collect::<Result<_, _>>()
                        .map_err(backend)?
                };
                for sid in members {
                    if delta_symbols.contains_key(&sid) {
                        continue;
                    }
                    let vh: Option<String> = tx
                        .prepare_cached(
                            "SELECT version_hash FROM head_symbols WHERE ref_name = ?1 AND symbol_id = ?2 AND alive = 1",
                        )
                        .map_err(backend)?
                        .query_row(params![ov, sid], |r| r.get(0))
                        .optional()
                        .map_err(backend)?;
                    if let Some(vh) = vh {
                        let sv = Self::load_sym_blob(tx, &vh)?;
                        Self::put_search_row(tx, ov, &sv, &ctr.path_meta)?;
                    }
                }
            }
            if Self::key_ctr_path(tx, base, cid)?.is_some_and(|p| p != ctr.path_meta) {
                Self::adopt_base_members_in_tx(tx, ov, base, cid)?;
            }
        }
        for (sid, sv) in delta_symbols {
            Self::mask_in_tx(tx, ov, MASK_SYM, sid)?;
            Self::adopt_base_container_in_tx(tx, ov, base, &sv.container_id)?;
            let path = Self::overlay_ctr_path(tx, ov, base, &sv.container_id)?.unwrap_or_default();
            let key = blob_keys.get(sid).unwrap_or(&sv.version_hash);
            Self::put_symbol_rows_in_tx(tx, ov, sv, key, &path)?;
        }
        Ok(())
    }

    /// Called BEFORE materialized index `base` applies a delta: every overlay layered on it
    /// adopts the pre-images of the rows that delta overwrites (and an absence mask for the ids it
    /// creates), so each keeps reading its own snapshot: O(k) per overlay, zero full copies.
    fn rebase_overlays_in_tx(
        tx: &rusqlite::Transaction<'_>,
        base: &str,
        delta_symbols: &BTreeMap<SymbolId, SymbolVersion>,
        delta_containers: &BTreeMap<ContainerId, Container>,
        deleted_containers: &BTreeSet<ContainerId>,
    ) -> Result<(), StoreError> {
        let overlays: Vec<String> = {
            let mut stmt = tx
                .prepare_cached(
                    "SELECT ov_key FROM head_overlays WHERE base_key = ?1 ORDER BY ov_key",
                )
                .map_err(backend)?;
            stmt.query_map(params![base], |r| r.get(0))
                .map_err(backend)?
                .collect::<Result<_, _>>()
                .map_err(backend)?
        };
        for ov in &overlays {
            for cid in delta_containers.keys().chain(deleted_containers) {
                Self::adopt_base_container_in_tx(tx, ov, base, cid)?;
                let new_base = delta_containers.get(cid).map(|c| c.path_meta.as_str());
                if Self::key_ctr_path(tx, ov, cid)?.as_deref() != new_base {
                    Self::adopt_base_members_in_tx(tx, ov, base, cid)?;
                }
            }
            for sid in delta_symbols.keys() {
                Self::adopt_base_symbol_in_tx(tx, ov, base, sid)?;
            }
        }
        Ok(())
    }

    /// Copy every row and mask of overlay `from` (over `base`) to the new overlay `to`: O(overlay).
    fn copy_overlay_in_tx(
        tx: &rusqlite::Transaction<'_>,
        from: &str,
        to: &str,
        base: &str,
    ) -> Result<(), StoreError> {
        tx.execute(
            "INSERT OR IGNORE INTO head_overlay_masks(ov_key, kind, id) \
             SELECT ?2, kind, id FROM head_overlay_masks WHERE ov_key = ?1",
            params![from, to],
        )
        .map_err(backend)?;
        tx.execute(
            "INSERT INTO head_containers(ref_name, container_id, container_hash, path_meta) \
             SELECT ?2, container_id, container_hash, path_meta FROM head_containers WHERE ref_name = ?1",
            params![from, to],
        )
        .map_err(backend)?;
        let versions: Vec<String> = {
            let mut stmt = tx
                .prepare_cached("SELECT version_hash FROM head_symbols WHERE ref_name = ?1")
                .map_err(backend)?;
            stmt.query_map(params![from], |r| r.get(0))
                .map_err(backend)?
                .collect::<Result<_, _>>()
                .map_err(backend)?
        };
        for vh in versions {
            let sv = Self::load_sym_blob(tx, &vh)?;
            let path = Self::overlay_ctr_path(tx, to, base, &sv.container_id)?.unwrap_or_default();
            Self::put_symbol_rows_in_tx(tx, to, &sv, &vh, &path)?;
        }
        Ok(())
    }

    /// Replace overlay `ov` (over `base`, serving `snapshot_id`) with a materialized index once it
    /// holds more than [`OVERLAY_MIN_MATERIALIZE_ROWS`] symbol rows AND more than
    /// `1 / OVERLAY_MATERIALIZE_DIVISOR` of its base's.
    fn materialize_large_overlay_in_tx(
        tx: &rusqlite::Transaction<'_>,
        ov: &str,
        base: &str,
        snapshot_id: &str,
    ) -> Result<(), StoreError> {
        if !Self::overlay_outgrew_base(tx, ov, base)? {
            return Ok(());
        }
        Self::drop_head_index_in_tx(tx, ov)?;
        let key = Self::fresh_index_key(tx, ov)?;
        Self::rebuild_head_index_in_tx(tx, &key, snapshot_id)
    }
}

impl ObjectStore for SqliteStore {
    fn put_snapshot(&mut self, mut snapshot: Snapshot) -> Result<SnapshotId, StoreError> {
        if snapshot.snapshot_id.is_empty() {
            snapshot.compute_id();
        }
        let sid = snapshot.snapshot_id.clone();

        {
            let mut conn = self.conn();
            let tx = conn.transaction().map_err(backend)?;
            {
                let mut sym_stmt = tx
                    .prepare_cached(
                        "INSERT OR IGNORE INTO symbol_blobs(version_hash, payload) VALUES (?1, ?2)",
                    )
                    .map_err(backend)?;
                let mut sym_idx_stmt = tx
                    .prepare_cached(
                        "INSERT OR IGNORE INTO snapshot_symbols(snapshot_id, symbol_id, version_hash, display_name, namespace, container_id, alive) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)",
                    )
                    .map_err(backend)?;
                for (sym_id, sv) in &snapshot.symbols {
                    let bytes = encode_blob(sv)?;
                    let key = Self::symbol_blob_key(&tx, sv)?;
                    sym_stmt.execute(params![key, bytes]).map_err(backend)?;
                    sym_idx_stmt
                        .execute(params![
                            sid,
                            sym_id,
                            key,
                            sv.display_name,
                            sv.namespace,
                            sv.container_id,
                            i64::from(sv.alive)
                        ])
                        .map_err(backend)?;
                }

                let mut ctr_stmt = tx
                    .prepare_cached(
                        "INSERT OR IGNORE INTO container_blobs(container_hash, payload) VALUES (?1, ?2)",
                    )
                    .map_err(backend)?;
                let mut ctr_idx_stmt = tx
                    .prepare_cached(
                        "INSERT OR IGNORE INTO snapshot_containers(snapshot_id, container_id, container_hash, path_meta) VALUES (?1, ?2, ?3, ?4)",
                    )
                    .map_err(backend)?;
                for (ctr_id, ctr) in &snapshot.containers {
                    let bytes = encode_blob(ctr)?;
                    ctr_stmt
                        .execute(params![ctr.container_hash, bytes])
                        .map_err(backend)?;
                    ctr_idx_stmt
                        .execute(params![sid, ctr_id, ctr.container_hash, ctr.path_meta])
                        .map_err(backend)?;
                }
            }

            // The `snapshot_symbols` / `snapshot_containers` rows above ARE the manifest.
            tx.execute(
                "INSERT OR IGNORE INTO snapshots(snapshot_id, parent_snapshot_id, sym_hashes, ctr_hashes) VALUES (?1, NULL, ?2, ?2)",
                params![sid, EMPTY_MANIFEST],
            )
            .map_err(backend)?;
            tx.commit().map_err(backend)?;
        }

        self.cache().insert(sid.clone(), snapshot);
        Ok(sid)
    }

    fn get_snapshot(&self, id: &str) -> Result<Snapshot, StoreError> {
        if let Some(hit) = self.cache().get(id) {
            return Ok(hit);
        }

        let conn = self.read_conn();
        let chain = Self::delta_chain(&conn, id)?;
        let (base_id, deltas) = chain
            .split_last()
            .ok_or_else(|| StoreError::SnapshotNotFound(id.to_string()))?;

        // Merge base rows, then delta rows oldest -> newest (`SACE.Delta.delta_chain_equiv_full`)
        let mut order: Vec<&str> = Vec::with_capacity(chain.len());
        order.push(base_id.as_str());
        for d in deltas.iter().rev() {
            order.push(d.as_str());
        }
        let (sym_hashes, ctr_hashes) = Self::manifest_from_index(&conn, &order)?;

        let mut symbols = BTreeMap::new();
        {
            let mut stmt = conn
                .prepare_cached("SELECT payload FROM symbol_blobs WHERE version_hash = ?1")
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            for (sym_id, vh) in sym_hashes {
                let bytes: Vec<u8> = stmt.query_row(params![vh], |r| r.get(0)).map_err(|_| {
                    StoreError::SnapshotNotFound(format!("missing symbol blob {vh}"))
                })?;
                let sv: SymbolVersion = decode_blob(&bytes)?;
                symbols.insert(sym_id, sv);
            }
        }

        let mut containers = BTreeMap::new();
        {
            let mut stmt = conn
                .prepare_cached("SELECT payload FROM container_blobs WHERE container_hash = ?1")
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            for (ctr_id, ch) in ctr_hashes {
                let bytes: Vec<u8> = stmt.query_row(params![ch], |r| r.get(0)).map_err(|_| {
                    StoreError::SnapshotNotFound(format!("missing container blob {ch}"))
                })?;
                let ctr: Container = decode_blob(&bytes)?;
                containers.insert(ctr_id, ctr);
            }
        }

        let snap = Snapshot {
            snapshot_id: id.to_string(),
            symbols,
            containers,
        };
        drop(conn);
        if snap.symbols.len() <= MAX_CACHED_SNAP_SYMS {
            self.cache().insert(id.to_string(), snap.clone());
        }
        Ok(snap)
    }

    fn has_snapshot(&self, id: &str) -> bool {
        if self.cache().entries.contains_key(id) {
            return true;
        }
        let conn = self.read_conn();
        conn.query_row(
            "SELECT 1 FROM snapshots WHERE snapshot_id = ?1",
            params![id],
            |_| Ok(()),
        )
        .optional()
        .unwrap_or(None)
        .is_some()
    }

    fn put_commit(&mut self, commit: Commit) -> Result<CommitId, StoreError> {
        // `seq` is the commit generation number the bounded DAG walks rely on (#26).
        sace_engine::dag::check_commit_seq(self, &commit)?;
        let cid = commit.commit_id.clone();
        let json = serde_json::to_string(&commit).map_err(codec_err)?;
        let conn = self.conn();
        conn.execute(
            "INSERT OR IGNORE INTO commits(commit_id, payload) VALUES (?1, ?2)",
            params![cid, json],
        )
        .map_err(backend)?;
        Ok(cid)
    }

    fn get_commit(&self, id: &str) -> Result<Commit, StoreError> {
        let conn = self.read_conn();
        let json: Option<String> = conn
            .query_row(
                "SELECT payload FROM commits WHERE commit_id = ?1",
                params![id],
                |r| r.get(0),
            )
            .optional()
            .map_err(|e| StoreError::CommitNotFound(e.to_string()))?;
        let Some(json) = json else {
            return Err(StoreError::CommitNotFound(id.to_string()));
        };
        serde_json::from_str(&json).map_err(|e| StoreError::CommitNotFound(e.to_string()))
    }

    fn get_ref(&self, name: &str) -> Result<CommitId, StoreError> {
        let conn = self.read_conn();
        let cid: Option<String> = conn
            .query_row(
                "SELECT commit_id FROM refs WHERE name = ?1",
                params![name],
                |r| r.get(0),
            )
            .optional()
            .map_err(|e| StoreError::RefNotFound(e.to_string()))?;
        cid.ok_or_else(|| StoreError::RefNotFound(name.to_string()))
    }

    /// Deletes the ref row in ONE immediate transaction with its HEAD index bookkeeping: the
    /// index of its HEAD snapshot survives while another ref still shares it (#74), and once no
    /// ref is left there every `head_*` / FTS5 / sync-marker / overlay row of it is purged (a
    /// materialized base outlives its last ref only while an overlay is layered on it, #77), so
    /// deleted branches leak no index rows.
    fn delete_ref(&mut self, name: &str) -> Result<CommitId, StoreError> {
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
            .map_err(backend)?;
        let previous: Option<String> = tx
            .query_row(
                "SELECT commit_id FROM refs WHERE name = ?1",
                params![name],
                |r| r.get(0),
            )
            .optional()
            .map_err(backend)?;
        let Some(previous) = previous else {
            return Err(StoreError::RefNotFound(name.to_string()));
        };
        let head = Self::commit_snapshot(&tx, &previous)?;
        tx.execute("DELETE FROM refs WHERE name = ?1", params![name])
            .map_err(backend)?;
        if let Some(head) = head {
            Self::prune_head_indexes_in_tx(&tx, Dedupe::At(&head))?;
        }
        tx.commit().map_err(backend)?;
        Ok(previous)
    }

    fn list_refs(&self) -> BTreeMap<RefName, CommitId> {
        let conn = self.read_conn();
        let mut out = BTreeMap::new();
        let Ok(mut stmt) = conn.prepare("SELECT name, commit_id FROM refs") else {
            return out;
        };
        if let Ok(rows) =
            stmt.query_map([], |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?)))
        {
            for row in rows.flatten() {
                out.insert(row.0, row.1);
            }
        }
        out
    }

    fn cas_ref(
        &mut self,
        name: &str,
        expected: Option<&str>,
        new_commit: CommitId,
    ) -> Result<(), StoreError> {
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
            .map_err(|e| StoreError::RefNotFound(e.to_string()))?;
        Self::cas_ref_in(&tx, name, expected, &new_commit)?;
        tx.commit()
            .map_err(|e| StoreError::RefNotFound(e.to_string()))?;
        Ok(())
    }

    fn ancestors(&self, commit_id: &str) -> Result<BTreeSet<CommitId>, StoreError> {
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        let first = self.get_commit(commit_id)?;
        visited.insert(first.commit_id.clone());
        queue.push_back(first);

        while let Some(c) = queue.pop_front() {
            for p in &c.parents {
                if visited.insert(p.clone())
                    && let Ok(pc) = self.get_commit(p)
                {
                    queue.push_back(pc);
                }
            }
        }
        Ok(visited)
    }

    fn pin_snapshot(&mut self, pin_id: &str, snapshot_id: SnapshotId) -> Result<(), StoreError> {
        let conn = self.conn();
        conn.execute(
            "INSERT OR IGNORE INTO gc_pins(pin_id, snapshot_id) VALUES (?1, ?2)",
            params![pin_id, snapshot_id],
        )
        .map_err(backend)?;
        Ok(())
    }

    fn narrow_pin(&mut self, pin_id: &str, keep_snapshot: SnapshotId) -> Result<(), StoreError> {
        let mut conn = self.conn();
        // One transaction: on any error it rolls back and the previous (superset) pins survive.
        let tx = conn
            .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
            .map_err(backend)?;
        tx.execute(
            "INSERT OR IGNORE INTO gc_pins(pin_id, snapshot_id) VALUES (?1, ?2)",
            params![pin_id, keep_snapshot],
        )
        .map_err(backend)?;
        let released = tx
            .execute(
                "DELETE FROM gc_pins WHERE pin_id = ?1 AND snapshot_id != ?2",
                params![pin_id, keep_snapshot],
            )
            .map_err(backend)?;
        // A released pin may have been the last one keeping a pinned overlay alive (#284).
        if released > 0 {
            Self::prune_pinned_indexes_in_tx(&tx)?;
        }
        tx.commit().map_err(backend)
    }

    fn unpin(&mut self, pin_id: &str) {
        let mut conn = self.conn();
        // Pin and the overlays only it kept alive go together (#284). Should the prune fail, the
        // bare pin is still released: a leftover overlay only retains storage (the next prune
        // reclaims it), never serves a wrong read.
        if let Ok(tx) = conn.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate) {
            let pruned = tx
                .execute("DELETE FROM gc_pins WHERE pin_id = ?1", params![pin_id])
                .map_err(backend)
                .and_then(|released| {
                    if released > 0 {
                        Self::prune_pinned_indexes_in_tx(&tx)?;
                    }
                    tx.commit().map_err(backend)
                });
            if pruned.is_ok() {
                return;
            }
        }
        let _ = conn.execute("DELETE FROM gc_pins WHERE pin_id = ?1", params![pin_id]);
    }

    /// Delta-parent-closure-safe offline GC (`models/delta.qnt`, `proofs/SACE/Delta.lean`):
    /// 1. Compacts any active ref's synced HEAD delta snapshot in-place from `head_symbols` /
    ///    `head_containers` into a standalone base snapshot (`parent_snapshot_id = NULL`) so
    ///    unpinned intermediate delta ancestors become safely reclaimable!
    /// 2. Marks every root (`refs ∪ gc_pins`) PLUS its reflexive-transitive delta-parent chain so
    ///    no surviving delta snapshot ever loses an ancestor!
    fn gc_sweep(&mut self) -> usize {
        let refs_map = self.list_refs();
        let mut ref_heads: Vec<(RefName, SnapshotId)> = Vec::new();
        let mut roots: BTreeSet<SnapshotId> = BTreeSet::new();
        for (rname, cid) in refs_map {
            if let Ok(c) = self.get_commit(&cid) {
                roots.insert(c.snapshot_id.clone());
                ref_heads.push((rname, c.snapshot_id));
            }
        }

        let mut conn = self.conn();

        // Step 0 (#74, #77): one HEAD index per ref-HEAD snapshot. Drops indexes (and overlays)
        // no ref's HEAD is at anymore and the identical per-branch copies written before #74.
        if let Ok(tx) = conn.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate) {
            let _ = Self::prune_head_indexes_in_tx(&tx, Dedupe::Everywhere)
                .and_then(|()| tx.commit().map_err(backend));
        }
        // A materialized base that outlived its refs (overlays layered on it, #77) is a root
        // too: its `head_*` rows reference blobs only its snapshot keeps alive.
        if let Ok(mut stmt) = conn.prepare("SELECT snapshot_id FROM head_refs_synced")
            && let Ok(rows) = stmt.query_map([], |r| r.get::<_, String>(0))
        {
            for sid in rows.flatten() {
                if roots.insert(sid.clone()) {
                    ref_heads.push((String::new(), sid));
                }
            }
        }

        // Step 1: Compact synced delta HEAD snapshots in-place into standalone base snapshots
        for (_, head_sid) in &ref_heads {
            let is_delta: bool = conn
                .query_row(
                    "SELECT parent_snapshot_id IS NOT NULL FROM snapshots WHERE snapshot_id = ?1",
                    params![head_sid],
                    |r| r.get::<_, i64>(0),
                )
                .optional()
                .unwrap_or(None)
                .unwrap_or(0)
                != 0;
            // The index of `head_sid` may be keyed by another ref sharing it (#74).
            let synced_key = Self::find_synced_head_ref(&conn, head_sid);

            if is_delta && let Ok(tx) = conn.transaction() {
                let compacted = if let Some(rname) = synced_key.as_ref() {
                    let _ = tx.execute(
                        "INSERT OR REPLACE INTO snapshot_symbols(snapshot_id, symbol_id, version_hash, display_name, namespace, container_id, alive) \
                         SELECT ?1, symbol_id, version_hash, display_name, namespace, container_id, alive \
                         FROM head_symbols WHERE ref_name = ?2",
                        params![head_sid, rname],
                    );
                    let _ = tx.execute(
                        "INSERT OR REPLACE INTO snapshot_containers(snapshot_id, container_id, container_hash, path_meta) \
                         SELECT ?1, container_id, container_hash, path_meta \
                         FROM head_containers WHERE ref_name = ?2",
                        params![head_sid, rname],
                    );
                    true
                } else {
                    // A ref left behind without an index (#74): compact from its delta chain.
                    Self::materialize_base_rows_in_tx(&tx, head_sid).unwrap_or(false)
                };
                if !compacted {
                    continue;
                }

                // The `snapshot_symbols` / `snapshot_containers` rows just copied ARE the full manifest.
                let _ = tx.execute(
                    "UPDATE snapshots SET parent_snapshot_id = NULL, sym_hashes = ?1, ctr_hashes = ?1 WHERE snapshot_id = ?2",
                    params![EMPTY_MANIFEST, head_sid],
                );
                let _ = tx.execute(
                    "DELETE FROM snapshot_sym_deltas WHERE snapshot_id = ?1",
                    params![head_sid],
                );
                let _ = tx.execute(
                    "DELETE FROM snapshot_ctr_deltas WHERE snapshot_id = ?1",
                    params![head_sid],
                );
                let _ = tx.commit();
            }
        }

        {
            if let Ok(mut stmt) = conn.prepare("SELECT snapshot_id FROM gc_pins")
                && let Ok(rows) = stmt.query_map([], |r| r.get::<_, String>(0))
            {
                for sid in rows.flatten() {
                    roots.insert(sid);
                }
            }
        }

        // Expand `keep` by walking `parent_snapshot_id` transitively (`delta_gc_closure_preserves_chain`)!
        let mut keep: BTreeSet<SnapshotId> = BTreeSet::new();
        for r in &roots {
            if let Ok(chain) = Self::delta_chain(&conn, r) {
                for anc in chain {
                    keep.insert(anc);
                }
            } else {
                keep.insert(r.clone());
            }
        }

        let mut all_snaps: Vec<SnapshotId> = Vec::new();
        {
            if let Ok(mut stmt) = conn.prepare("SELECT snapshot_id FROM snapshots")
                && let Ok(rows) = stmt.query_map([], |r| r.get::<_, String>(0))
            {
                for sid in rows.flatten() {
                    all_snaps.push(sid);
                }
            }
        }

        let dead_snaps: Vec<SnapshotId> = all_snaps
            .into_iter()
            .filter(|s| !keep.contains(s))
            .collect();
        let reclaimed = dead_snaps.len();

        if !dead_snaps.is_empty()
            && let Ok(tx) = conn.transaction()
        {
            for sid in &dead_snaps {
                let _ = tx.execute("DELETE FROM snapshots WHERE snapshot_id = ?1", params![sid]);
                let _ = tx.execute(
                    "DELETE FROM snapshot_symbols WHERE snapshot_id = ?1",
                    params![sid],
                );
                let _ = tx.execute(
                    "DELETE FROM snapshot_containers WHERE snapshot_id = ?1",
                    params![sid],
                );
                let _ = tx.execute(
                    "DELETE FROM snapshot_sym_deltas WHERE snapshot_id = ?1",
                    params![sid],
                );
                let _ = tx.execute(
                    "DELETE FROM snapshot_ctr_deltas WHERE snapshot_id = ?1",
                    params![sid],
                );
            }

            // Reclaim blobs unreferenced by any surviving snapshot (base or delta)
            let (live_sym_hashes, live_ctr_hashes) = Self::live_blob_hashes(&tx);

            let mut dead_sym_blobs = Vec::new();
            if let Ok(mut stmt) = tx.prepare("SELECT version_hash FROM symbol_blobs")
                && let Ok(rows) = stmt.query_map([], |r| r.get::<_, String>(0))
            {
                for h in rows.flatten() {
                    if !live_sym_hashes.contains(&h) {
                        dead_sym_blobs.push(h);
                    }
                }
            }
            for h in dead_sym_blobs {
                let _ = tx.execute(
                    "DELETE FROM symbol_blobs WHERE version_hash = ?1",
                    params![h],
                );
            }

            let mut dead_ctr_blobs = Vec::new();
            if let Ok(mut stmt) = tx.prepare("SELECT container_hash FROM container_blobs")
                && let Ok(rows) = stmt.query_map([], |r| r.get::<_, String>(0))
            {
                for h in rows.flatten() {
                    if !live_ctr_hashes.contains(&h) {
                        dead_ctr_blobs.push(h);
                    }
                }
            }
            for h in dead_ctr_blobs {
                let _ = tx.execute(
                    "DELETE FROM container_blobs WHERE container_hash = ?1",
                    params![h],
                );
            }

            let _ = tx.commit();
        }

        drop(conn);
        self.cache().retain_only(&keep);
        reclaimed
    }

    // ── Lightning-Fast O(1) / O(k) RAM Point-Indexed + FTS5 + Reverse-Edge Queries ──

    fn get_symbol_in_snapshot(
        &self,
        snapshot_id: &str,
        symbol_id: &str,
    ) -> Result<Option<SymbolVersion>, StoreError> {
        let conn = self.read_conn();
        match Self::resolve_sym_hash(&conn, snapshot_id, symbol_id)? {
            Some(vh) => Ok(Some(Self::load_sym_blob(&conn, &vh)?)),
            None => Ok(None),
        }
    }

    fn get_symbols_in_snapshot(
        &self,
        snapshot_id: &str,
        symbol_ids: &BTreeSet<SymbolId>,
    ) -> Result<BTreeMap<SymbolId, SymbolVersion>, StoreError> {
        if symbol_ids.is_empty() {
            return Ok(BTreeMap::new());
        }
        let conn = self.read_conn();
        let mut out = BTreeMap::new();
        for sid in symbol_ids {
            if let Some(vh) = Self::resolve_sym_hash(&conn, snapshot_id, sid)? {
                out.insert(sid.clone(), Self::load_sym_blob(&conn, &vh)?);
            }
        }
        Ok(out)
    }

    fn symbol_versions_in_snapshot(
        &self,
        snapshot_id: &str,
        symbol_ids: &BTreeSet<SymbolId>,
    ) -> Result<BTreeMap<SymbolId, VersionHash>, StoreError> {
        if symbol_ids.is_empty() {
            return Ok(BTreeMap::new());
        }
        let conn = self.read_conn();
        let mut out = BTreeMap::new();
        for sid in symbol_ids {
            if let Some(vh) = Self::resolve_sym_hash(&conn, snapshot_id, sid)? {
                out.insert(sid.clone(), vh);
            }
        }
        Ok(out)
    }

    fn search_symbols_in_snapshot(
        &self,
        snapshot_id: &str,
        query: &str,
        limit: usize,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        self.search_exact(snapshot_id, query, &SearchFilter::new(limit))
    }

    fn search_symbols_filtered_in_snapshot(
        &self,
        snapshot_id: &str,
        query: &str,
        filter: &SearchFilter,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        self.search_exact(snapshot_id, query, filter)
    }

    fn search_symbols_bm25_in_snapshot(
        &self,
        snapshot_id: &str,
        query: &str,
        filter: &SearchFilter,
    ) -> Result<Vec<ScoredSymbol>, StoreError> {
        if filter.limit == 0 {
            return Ok(Vec::new());
        }
        let Some(match_q) = sace_engine::search::fts5_match_query(query) else {
            return Ok(Vec::new());
        };
        let Some((conn, idx)) = self.leased_head_idx(snapshot_id)? else {
            // Historical snapshot: rank it in memory (same columns and weights).
            let snap = self.get_snapshot(snapshot_id)?;
            return Ok(sace_engine::search::bm25_rank_snapshot(
                &snap, query, filter,
            ));
        };
        let [w_name, w_path, w_contract, w_doc] = sace_engine::search::BM25_WEIGHTS;
        // Phase 1: rank ids only (integer-keyed joins, no blob decoding) with every filter
        // applied before LIMIT. Phase 2: decode just the top `limit` blobs.
        let mut sql = format!(
            "SELECT m.symbol_id, bm25(head_search_fts, {w_name:.1}, {w_path:.1}, {w_contract:.1}, {w_doc:.1}) AS score \
             FROM head_search_fts \
             JOIN head_search_fts_ids m ON m.id = head_search_fts.rowid"
        );
        let mut args: Vec<rusqlite::types::Value> = vec![match_q.into(), idx.key.clone().into()];
        if let Some(prefix) = filter.path_prefix.as_deref().filter(|p| !p.is_empty()) {
            sql.push_str(
                " JOIN head_containers c ON c.ref_name = m.ref_name AND c.container_id = m.container_id \
                 AND c.path_meta >= ?3",
            );
            args.push(prefix.to_string().into());
            if let Some(hi) = Self::prefix_upper_bound(prefix) {
                sql.push_str(" AND c.path_meta < ?4");
                args.push(hi.into());
            }
        }
        sql.push_str(" WHERE head_search_fts MATCH ?1 AND m.ref_name = ?2");
        if !sace_engine::search::query_wants_stmt_symbols(query) {
            // Hide `__stmt_N` statement pseudo-symbols (pure noise for BM25) unless the query
            // asks for them. `substr`, never `LIKE`: `_` is a LIKE wildcard.
            let prefix = sace_engine::search::STMT_PSEUDO_PREFIX;
            let _ = write!(
                sql,
                " AND NOT EXISTS (SELECT 1 FROM head_symbols hs \
                 WHERE hs.ref_name = m.ref_name AND hs.symbol_id = m.symbol_id \
                 AND substr(hs.display_name, 1, {}) = '{prefix}')",
                prefix.len()
            );
        }
        if let Some(kind) = filter.kind.as_deref() {
            args.push(kind.to_string().into());
            let _ = write!(sql, " AND m.kind = ?{}", args.len());
        }
        args.push(sql_limit(filter.limit).into());
        let _ = write!(
            sql,
            " ORDER BY score ASC, m.symbol_id ASC LIMIT ?{}",
            args.len()
        );
        // Rank each layer with the same SQL (key in `?2`): one FTS5 table, so `bm25()` scores of
        // base and overlay rows are directly comparable. The base drops masked ids (over-fetched
        // by that many) and the layers are merged on (score, symbol_id) like the SQL order.
        let masked = Self::masked_ids(&conn, &idx, MASK_SYM)?;
        let mut ranked: Vec<(String, f64, &str)> = Vec::new();
        {
            let mut stmt = conn.prepare_cached(&sql).map_err(backend)?;
            let last = args.len() - 1;
            for (key, is_base) in std::iter::once((idx.key.as_str(), true))
                .chain(idx.ov.as_deref().map(|ov| (ov, false)))
            {
                args[1] = key.to_string().into();
                if is_base {
                    args[last] = sql_limit(filter.limit.saturating_add(masked.len())).into();
                }
                let rows = stmt
                    .query_map(rusqlite::params_from_iter(args.iter()), |r| {
                        Ok((r.get::<_, String>(0)?, r.get::<_, f64>(1)?))
                    })
                    .map_err(backend)?;
                for row in rows {
                    let (sid, score) = row.map_err(backend)?;
                    if !(is_base && masked.contains(&sid)) {
                        ranked.push((sid, score, key));
                    }
                }
            }
        }
        if idx.ov.is_some() {
            ranked.sort_by(|a, b| a.1.total_cmp(&b.1).then_with(|| a.0.cmp(&b.0)));
            ranked.truncate(filter.limit);
        }
        let mut blob = conn
            .prepare_cached(
                "SELECT b.payload FROM head_symbols s \
                 JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                 WHERE s.ref_name = ?1 AND s.symbol_id = ?2 AND s.alive = 1",
            )
            .map_err(backend)?;
        let mut out = Vec::with_capacity(ranked.len());
        for (sid, score, key) in ranked {
            let bytes: Option<Vec<u8>> = blob
                .query_row(params![key, sid], |r| r.get(0))
                .optional()
                .map_err(backend)?;
            if let Some(bytes) = bytes {
                out.push(ScoredSymbol {
                    symbol: decode_blob(&bytes)?,
                    // FTS5 `bm25()` is "lower is better"; expose "higher is better".
                    score: -score,
                });
            }
        }
        Ok(out)
    }

    fn unresolved_edge_stats_in_snapshot(
        &self,
        snapshot_id: &str,
        target_name: &str,
    ) -> Result<(usize, usize), StoreError> {
        let Some((conn, idx)) = self.leased_head_idx(snapshot_id)? else {
            let snap = self.get_snapshot(snapshot_id)?;
            let mut total = 0;
            let mut matching = 0;
            for (_, sv) in snap.live_symbols() {
                for e in sv.refs.iter().filter(|e| e.kind == EdgeKind::Unresolved) {
                    total += 1;
                    if sace_engine::search::unresolved_names_target(&e.to, target_name) {
                        matching += 1;
                    }
                }
            }
            return Ok((total, matching));
        };
        let mut total: i64 = conn
            .query_row(
                "SELECT COUNT(*) FROM head_unresolved_edges WHERE ref_name = ?1",
                params![idx.key],
                |r| r.get(0),
            )
            .map_err(backend)?;
        if let Some(ov) = idx.ov.as_deref() {
            // Minus the base edges of masked symbols, plus the overlay's own edges.
            let hidden: i64 = conn
                .query_row(
                    "SELECT COUNT(*) FROM head_overlay_masks k \
                     JOIN head_unresolved_edges e ON e.ref_name = ?1 AND e.from_id = k.id \
                     WHERE k.ov_key = ?2 AND k.kind = ?3",
                    params![idx.key, ov, MASK_SYM],
                    |r| r.get(0),
                )
                .map_err(backend)?;
            let own: i64 = conn
                .query_row(
                    "SELECT COUNT(*) FROM head_unresolved_edges WHERE ref_name = ?1",
                    params![ov],
                    |r| r.get(0),
                )
                .map_err(backend)?;
            total = total - hidden + own;
        }
        let mut matching = 0usize;
        if !target_name.is_empty() {
            let pat = format!(
                "%{}%",
                target_name
                    .replace('\\', "\\\\")
                    .replace('%', "\\%")
                    .replace('_', "\\_")
            );
            let mut stmt = conn
                .prepare_cached(
                    "SELECT from_id, to_name FROM head_unresolved_edges \
                     WHERE ref_name = ?1 AND to_name LIKE ?2 ESCAPE '\\'",
                )
                .map_err(backend)?;
            let masked = Self::masked_ids(&conn, &idx, MASK_SYM)?;
            for (key, is_base) in std::iter::once((idx.key.as_str(), true))
                .chain(idx.ov.as_deref().map(|ov| (ov, false)))
            {
                let rows = stmt
                    .query_map(params![key, pat], |r| {
                        Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?))
                    })
                    .map_err(backend)?;
                for row in rows {
                    let (from, to) = row.map_err(backend)?;
                    if !(is_base && masked.contains(&from))
                        && sace_engine::search::unresolved_names_target(&to, target_name)
                    {
                        matching += 1;
                    }
                }
            }
        }
        Ok((usize::try_from(total).unwrap_or(0), matching))
    }

    fn changed_containers_between(
        &self,
        base_snapshot_id: &str,
        target_snapshot_id: &str,
    ) -> Result<Option<BTreeSet<ContainerId>>, StoreError> {
        if base_snapshot_id == target_snapshot_id {
            return Ok(Some(BTreeSet::new()));
        }
        let conn = self.read_conn();
        // Caller expansion needs the O(deg) `head_edges` index of an indexed target.
        let Some(idx) = Self::head_idx(&conn, target_snapshot_id)? else {
            return Ok(None);
        };
        // 1. `target` must descend from `base` within MAX_CHANGED_DELTA_STEPS delta steps.
        let mut chain: Vec<String> = Vec::new();
        let mut cur = target_snapshot_id.to_string();
        let mut found = false;
        {
            let mut parent_stmt = conn
                .prepare_cached("SELECT parent_snapshot_id FROM snapshots WHERE snapshot_id = ?1")
                .map_err(backend)?;
            for _ in 0..MAX_CHANGED_DELTA_STEPS {
                let parent: Option<Option<String>> = parent_stmt
                    .query_row(params![cur], |r| r.get(0))
                    .optional()
                    .map_err(backend)?;
                let Some(Some(parent)) = parent else {
                    break;
                };
                chain.push(std::mem::replace(&mut cur, parent));
                if cur == base_snapshot_id {
                    found = true;
                    break;
                }
            }
        }
        if !found {
            return Ok(None);
        }
        // 2. Every container and symbol any delta layer touched (newest record first).
        let mut out: BTreeSet<ContainerId> = BTreeSet::new();
        let mut syms: BTreeMap<SymbolId, (String, String, String, bool)> = BTreeMap::new();
        {
            let mut ctr_stmt = conn
                .prepare_cached(
                    "SELECT container_id, container_hash, path_meta FROM snapshot_ctr_deltas WHERE snapshot_id = ?1",
                )
                .map_err(backend)?;
            let mut sym_stmt = conn
                .prepare_cached(
                    "SELECT symbol_id, display_name, namespace, container_id, alive \
                     FROM snapshot_sym_deltas WHERE snapshot_id = ?1",
                )
                .map_err(backend)?;
            for d in &chain {
                let rows = ctr_stmt
                    .query_map(params![d], |r| {
                        Ok((
                            r.get::<_, String>(0)?,
                            r.get::<_, String>(1)?,
                            r.get::<_, String>(2)?,
                        ))
                    })
                    .map_err(backend)?;
                for row in rows {
                    let (cid, hash, path) = row.map_err(backend)?;
                    // A path change re-addresses imports and `dep_order` of OTHER containers
                    // with no reverse index to find them: give up (callers diff in full).
                    if hash != CTR_TOMBSTONE
                        && let Some(bh) = Self::resolve_ctr_hash(&conn, base_snapshot_id, &cid)?
                        && Self::load_ctr_blob(&conn, &bh)?.path_meta != path
                    {
                        return Ok(None);
                    }
                    out.insert(cid);
                }
                let rows = sym_stmt
                    .query_map(params![d], |r| {
                        Ok((
                            r.get::<_, String>(0)?,
                            (
                                r.get::<_, String>(1)?,
                                r.get::<_, String>(2)?,
                                r.get::<_, String>(3)?,
                                r.get::<_, i64>(4)? != 0,
                            ),
                        ))
                    })
                    .map_err(backend)?;
                for row in rows {
                    let (sid, meta) = row.map_err(backend)?;
                    syms.entry(sid).or_insert(meta);
                }
            }
        }
        // 3. Each changed symbol's container at BOTH ends (a move records only the new one), and
        //    the containers of live callers of every symbol whose name / namespace / container /
        //    liveness changed (their derived imports change).
        for (sid, new_meta) in &syms {
            out.insert(new_meta.2.clone());
            let old_meta = Self::resolve_sym_meta(&conn, base_snapshot_id, sid)?;
            if let Some(old) = &old_meta {
                out.insert(old.2.clone());
            }
            let face_changed = old_meta.as_ref().is_some_and(|old| old != new_meta);
            if face_changed {
                for caller in Self::head_callers(&conn, &idx, sid)? {
                    if let Some(c) = Self::head_live_ctr_of(&conn, &idx, &caller)? {
                        out.insert(c);
                    }
                }
            }
        }
        Ok(Some(out))
    }

    fn list_containers_in_snapshot(
        &self,
        snapshot_id: &str,
        prefix: &str,
    ) -> Result<Vec<Container>, StoreError> {
        let conn = self.read_conn();
        if let Some(idx) = Self::head_idx(&conn, snapshot_id)? {
            // Full scan, or a true B-tree range scan `[prefix, hi)` on `idx_hc_path` (< 1 ms on
            // 61k containers!), run per layer and merged in `container_id` order.
            let (sql, range) = if prefix.is_empty() {
                (
                    "SELECT b.payload FROM head_containers c \
                     JOIN container_blobs b ON b.container_hash = c.container_hash \
                     WHERE c.ref_name = ?1 ORDER BY c.container_id ASC",
                    Vec::new(),
                )
            } else if let Some(hi) = Self::prefix_upper_bound(prefix) {
                (
                    "SELECT b.payload FROM head_containers c \
                     JOIN container_blobs b ON b.container_hash = c.container_hash \
                     WHERE c.ref_name = ?1 AND c.path_meta >= ?2 AND c.path_meta < ?3 \
                     ORDER BY c.container_id ASC",
                    vec![prefix.to_string(), hi],
                )
            } else {
                return Ok(Vec::new());
            };
            let args = |key: &str| {
                rusqlite::params_from_iter(std::iter::once(key.to_string()).chain(range.clone()))
            };
            let mut stmt = conn
                .prepare_cached(sql)
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let ov_rows: Vec<Container> = match idx.ov.as_deref() {
                Some(ov) => Self::decoded_rows(&mut stmt, args(ov))?,
                None => Vec::new(),
            };
            let masked = Self::masked_ids(&conn, &idx, MASK_CTR)?;
            let mut rows = stmt
                .query(args(&idx.key))
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut out = Vec::new();
            Self::merge_layers(
                || Self::next_decoded(&mut rows),
                ov_rows,
                Self::ctr_id_of,
                &masked,
                |ctr| {
                    out.push(ctr);
                    Ok(true)
                },
            )?;
            return Ok(out);
        }

        Self::historical_containers(&conn, snapshot_id, prefix, usize::MAX)
    }

    fn container_paths_in_snapshot(
        &self,
        snapshot_id: &str,
    ) -> Result<BTreeSet<String>, StoreError> {
        let conn = self.read_conn();
        if let Some(idx) = Self::head_idx(&conn, snapshot_id)? {
            let masked = Self::masked_ids(&conn, &idx, MASK_CTR)?;
            let mut stmt = conn
                .prepare_cached(
                    "SELECT container_id, path_meta FROM head_containers WHERE ref_name = ?1",
                )
                .map_err(backend)?;
            let mut out = BTreeSet::new();
            for (key, is_base) in std::iter::once((idx.key.as_str(), true))
                .chain(idx.ov.as_deref().map(|ov| (ov, false)))
            {
                let rows = stmt
                    .query_map(params![key], |r| {
                        Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?))
                    })
                    .map_err(backend)?;
                for row in rows {
                    let (cid, path) = row.map_err(backend)?;
                    if !(is_base && masked.contains(&cid)) {
                        out.insert(path);
                    }
                }
            }
            return Ok(out);
        }
        drop(conn);
        Ok(self
            .list_containers_in_snapshot(snapshot_id, "")?
            .into_iter()
            .map(|c| c.path_meta)
            .collect())
    }

    fn container_count_in_snapshot(&self, snapshot_id: &str) -> Result<usize, StoreError> {
        let conn = self.read_conn();
        if let Some(idx) = Self::head_idx(&conn, snapshot_id)? {
            let count = |key: &str| -> Result<i64, StoreError> {
                conn.query_row(
                    "SELECT COUNT(*) FROM head_containers WHERE ref_name = ?1",
                    params![key],
                    |r| r.get(0),
                )
                .map_err(backend)
            };
            let mut n = count(&idx.key)?;
            if let Some(ov) = idx.ov.as_deref() {
                let hidden: i64 = conn
                    .query_row(
                        "SELECT COUNT(*) FROM head_overlay_masks k \
                         JOIN head_containers c ON c.ref_name = ?1 AND c.container_id = k.id \
                         WHERE k.ov_key = ?2 AND k.kind = ?3",
                        params![idx.key, ov, MASK_CTR],
                        |r| r.get(0),
                    )
                    .map_err(backend)?;
                n = n - hidden + count(ov)?;
            }
            return Ok(usize::try_from(n).unwrap_or(0));
        }
        drop(conn);
        Ok(self.list_containers_in_snapshot(snapshot_id, "")?.len())
    }

    fn container_members_in_snapshot(
        &self,
        snapshot_id: &str,
        container_id: &str,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        let conn = self.read_conn();
        if let Some(idx) = Self::head_idx(&conn, snapshot_id)? {
            let mut stmt = conn
                .prepare_cached(
                    "SELECT b.payload FROM head_symbols s INDEXED BY idx_hs_ctr \
                     JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                     WHERE s.ref_name = ?1 AND s.container_id = ?2 AND s.alive = 1",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut out: Vec<SymbolVersion> =
                Self::decoded_rows(&mut stmt, params![idx.key, container_id])?;
            if let Some(ov) = idx.ov.as_deref() {
                let masked = Self::masked_ids(&conn, &idx, MASK_SYM)?;
                out.retain(|sv| !masked.contains(&sv.symbol_id));
                out.extend(Self::decoded_rows::<SymbolVersion>(
                    &mut stmt,
                    params![ov, container_id],
                )?);
            }
            out.sort_by(|a, b| a.symbol_id.cmp(&b.symbol_id));
            return Ok(out);
        }

        // Historical delta snapshot: collect candidate symbol_ids from base + delta layers
        let chain = Self::delta_chain(&conn, snapshot_id)?;
        let (base_id, deltas) = chain
            .split_last()
            .ok_or_else(|| StoreError::SnapshotNotFound(snapshot_id.to_string()))?;
        let mut cand_ids: BTreeSet<SymbolId> = BTreeSet::new();
        {
            let mut stmt = conn
                .prepare_cached(
                    "SELECT symbol_id FROM snapshot_symbols WHERE snapshot_id = ?1 AND container_id = ?2",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            for id in stmt
                .query_map(params![base_id, container_id], |r| r.get::<_, String>(0))
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?
                .flatten()
            {
                cand_ids.insert(id);
            }
        }
        for d_sid in deltas {
            let mut stmt = conn
                .prepare_cached(
                    "SELECT symbol_id FROM snapshot_sym_deltas WHERE snapshot_id = ?1 AND container_id = ?2",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            for id in stmt
                .query_map(params![d_sid, container_id], |r| r.get::<_, String>(0))
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?
                .flatten()
            {
                cand_ids.insert(id);
            }
        }
        let mut out = Vec::new();
        for sid in cand_ids {
            if let Some(vh) = Self::resolve_sym_hash_on_chain(&conn, &chain, &sid)?
                && let Ok(sv) = Self::load_sym_blob(&conn, &vh)
                && sv.alive
                && sv.container_id == container_id
            {
                out.push(sv);
            }
        }
        Ok(out)
    }

    fn get_containers_in_snapshot(
        &self,
        snapshot_id: &str,
        container_ids: &BTreeSet<ContainerId>,
    ) -> Result<BTreeMap<ContainerId, Container>, StoreError> {
        if container_ids.is_empty() {
            return Ok(BTreeMap::new());
        }
        let conn = self.read_conn();
        let mut out = BTreeMap::new();
        for cid in container_ids {
            if let Some(ch) = Self::resolve_ctr_hash(&conn, snapshot_id, cid)? {
                out.insert(cid.clone(), Self::load_ctr_blob(&conn, &ch)?);
            }
        }
        Ok(out)
    }

    fn reverse_callers_in_snapshot(
        &self,
        snapshot_id: &str,
        target_id: &str,
    ) -> Result<BTreeSet<SymbolId>, StoreError> {
        let conn = self.read_conn();
        if let Some(idx) = Self::head_idx(&conn, snapshot_id)? {
            return Self::head_callers(&conn, &idx, target_id);
        }

        // Historical snapshot fallback: use any synced head_edges if same base, or scan deltas
        // Check if any ref's HEAD has `snapshot_id` in its delta chain; if so, start from head_edges + check symbols touched in intervening deltas!
        let mut out = BTreeSet::new();
        if let Ok(Some((ref_name, head_sid))) = conn
            .query_row(
                "SELECT ref_name, snapshot_id FROM head_refs_synced LIMIT 1",
                [],
                |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?)),
            )
            .optional()
            && let Ok(head_chain) = Self::delta_chain(&conn, &head_sid)
            && head_chain.iter().any(|s| s == snapshot_id)
        {
            // Candidate callers = current head callers ∪ symbols modified between snapshot_id and head_sid
            let mut cands: BTreeSet<SymbolId> = BTreeSet::new();
            {
                let mut stmt = conn
                    .prepare_cached(
                        "SELECT from_id FROM head_edges WHERE ref_name = ?1 AND to_id = ?2",
                    )
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
                for id in stmt
                    .query_map(params![ref_name, target_id], |r| r.get::<_, String>(0))
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?
                    .flatten()
                {
                    cands.insert(id);
                }
            }
            for sid in &head_chain {
                if sid == snapshot_id {
                    break;
                }
                if let Ok(mut stmt) = conn.prepare_cached(
                    "SELECT symbol_id FROM snapshot_sym_deltas WHERE snapshot_id = ?1",
                ) && let Ok(rows) = stmt.query_map(params![sid], |r| r.get::<_, String>(0))
                {
                    for id in rows.flatten() {
                        cands.insert(id);
                    }
                }
            }
            for cid in cands {
                if let Some(vh) = Self::resolve_sym_hash(&conn, snapshot_id, &cid)?
                    && let Ok(sv) = Self::load_sym_blob(&conn, &vh)
                    && sv.alive
                    && (sv
                        .refs
                        .iter()
                        .any(|e| e.to == target_id && e.kind != EdgeKind::Unresolved)
                        || sv.parent_id.as_deref() == Some(target_id))
                {
                    out.insert(cid);
                }
            }
            return Ok(out);
        }

        // General fallback (small DBs / unlinked snapshots)
        drop(conn);
        let snap = self.get_snapshot(snapshot_id)?;
        for sv in snap.symbols.values() {
            if sv.alive
                && (sv
                    .refs
                    .iter()
                    .any(|e| e.to == target_id && e.kind != EdgeKind::Unresolved)
                    || sv.parent_id.as_deref() == Some(target_id))
            {
                out.insert(sv.symbol_id.clone());
            }
        }
        Ok(out)
    }

    fn find_scope_collision_in_snapshot(
        &self,
        snapshot_id: &str,
        key: &ScopeKey,
        exclude: &BTreeSet<SymbolId>,
    ) -> Result<Option<SymbolId>, StoreError> {
        let conn = self.read_conn();
        if let Some(idx) = Self::head_idx(&conn, snapshot_id)? {
            let mut stmt = conn
                .prepare_cached(
                    "SELECT symbol_id, version_hash FROM head_symbols \
                     WHERE ref_name = ?1 AND container_id = ?2 AND namespace = ?3 AND display_name = ?4 AND alive = 1",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            // The overlay's own rows first, then the base rows it does not mask.
            for (layer, is_base) in idx
                .ov
                .as_deref()
                .map(|ov| (ov, false))
                .into_iter()
                .chain(std::iter::once((idx.key.as_str(), true)))
            {
                let rows: Vec<(String, String)> = stmt
                    .query_map(
                        params![layer, key.container_id, key.namespace, key.display_name],
                        |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?)),
                    )
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?
                    .flatten()
                    .collect();
                for (other_id, version_hash) in rows {
                    let hidden = is_base && Self::hides(&conn, &idx, MASK_SYM, &other_id)?;
                    // `head_symbols` indexes `(container, namespace, name)`; the structural
                    // parent (issue #278) is checked on the few same-named candidates' blobs, so
                    // existing v1 databases need no new column or index.
                    if !hidden
                        && !exclude.contains(&other_id)
                        && Self::load_sym_blob(&conn, &version_hash)?.parent_id == key.parent_id
                    {
                        return Ok(Some(other_id));
                    }
                }
            }
            return Ok(None);
        }
        drop(conn);
        for sv in self.container_members_in_snapshot(snapshot_id, &key.container_id)? {
            if !exclude.contains(&sv.symbol_id) && &sv.scope_key() == key {
                return Ok(Some(sv.symbol_id));
            }
        }
        Ok(None)
    }

    fn find_container_by_path_in_snapshot(
        &self,
        snapshot_id: &str,
        path: &str,
    ) -> Result<Option<ContainerId>, StoreError> {
        let conn = self.read_conn();
        let sql_err = |e: rusqlite::Error| StoreError::SnapshotNotFound(e.to_string());
        if let Some(idx) = Self::head_idx(&conn, snapshot_id)? {
            // O(1) on the `idx_hc_path` B-tree (tombstoned containers are absent from HEAD): the
            // lowest id per layer, skipping base ids the overlay masks.
            let mut stmt = conn
                .prepare_cached(
                    "SELECT container_id FROM head_containers WHERE ref_name = ?1 AND path_meta = ?2 \
                     ORDER BY container_id ASC",
                )
                .map_err(sql_err)?;
            let mut best: Option<String> = None;
            for (layer, is_base) in std::iter::once((idx.key.as_str(), true))
                .chain(idx.ov.as_deref().map(|ov| (ov, false)))
            {
                let mut rows = stmt.query(params![layer, path]).map_err(sql_err)?;
                while let Some(row) = rows.next().map_err(sql_err)? {
                    let cid: String = row.get(0).map_err(sql_err)?;
                    if is_base && Self::hides(&conn, &idx, MASK_CTR, &cid)? {
                        continue;
                    }
                    if best.as_ref().is_none_or(|b| cid < *b) {
                        best = Some(cid);
                    }
                    break;
                }
            }
            return Ok(best);
        }
        // Historical snapshot: candidate ids owning `path` in the base or any delta layer
        // (`idx_sc_path` / `idx_scd_path`), resolved at `snapshot_id`.
        let chain = Self::delta_chain(&conn, snapshot_id)?;
        let (base_id, deltas) = chain
            .split_last()
            .ok_or_else(|| StoreError::SnapshotNotFound(snapshot_id.to_string()))?;
        let mut ids: BTreeSet<String> = BTreeSet::new();
        let mut b_stmt = conn
            .prepare_cached(
                "SELECT container_id FROM snapshot_containers WHERE snapshot_id = ?1 AND path_meta = ?2",
            )
            .map_err(sql_err)?;
        ids.extend(
            b_stmt
                .query_map(params![base_id, path], |r| r.get::<_, String>(0))
                .map_err(sql_err)?
                .flatten(),
        );
        let mut d_stmt = conn
            .prepare_cached(
                "SELECT container_id FROM snapshot_ctr_deltas WHERE snapshot_id = ?1 AND path_meta = ?2",
            )
            .map_err(sql_err)?;
        for d_sid in deltas {
            ids.extend(
                d_stmt
                    .query_map(params![d_sid, path], |r| r.get::<_, String>(0))
                    .map_err(sql_err)?
                    .flatten(),
            );
        }
        for cid in ids {
            if let Some(ch) = Self::resolve_ctr_hash(&conn, snapshot_id, &cid)?
                && Self::load_ctr_blob(&conn, &ch)?.path_meta == path
            {
                return Ok(Some(cid));
            }
        }
        Ok(None)
    }

    fn grep_in_snapshot(
        &self,
        snapshot_id: &str,
        pattern: &str,
        limit: usize,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        self.grep_filtered_in_snapshot(snapshot_id, pattern, "", limit)
    }

    fn grep_filtered_in_snapshot(
        &self,
        snapshot_id: &str,
        pattern: &str,
        prefix: &str,
        limit: usize,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        let conn = self.read_conn();
        if limit == 0 {
            return Ok(Vec::new());
        }
        let idx = Self::head_idx(&conn, snapshot_id)?;
        // Trigram index path: patterns of >= 3 chars on a HEAD whose body index is synced (for an
        // overlay: its base's; the overlay's own body rows move with every write). The FTS5
        // phrase query narrows candidates; `contains` re-checks every hit so results are
        // byte-for-byte the streaming scan's (`symbol_id` order, exact case-sensitive substring).
        let fts_idx = if pattern.chars().count() < 3 {
            None
        } else if let Some(over) = idx.as_ref().filter(|i| i.ov.is_some()) {
            match Self::index_snapshot(&conn, &over.key)? {
                Some(base_sid) => Self::find_body_fts_ref(&conn, &base_sid)?
                    .filter(|k| *k == over.key)
                    .map(|_| over.clone()),
                None => None,
            }
        } else {
            Self::find_body_fts_ref(&conn, snapshot_id)?.map(|key| HeadIdx { key, ov: None })
        };
        let plan = match (fts_idx, idx) {
            (Some(fi), _) => Some((
                fi,
                // Body index rows of the layer, newest record per symbol via `head_symbols`.
                "SELECT b.payload FROM head_bodies_fts f \
                 CROSS JOIN head_bodies_fts_ids m ON m.id = f.rowid \
                 CROSS JOIN head_symbols s ON s.ref_name = m.ref_name AND s.symbol_id = m.symbol_id \
                 CROSS JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                 WHERE head_bodies_fts MATCH ?2 AND m.ref_name = ?1 AND s.alive = 1 \
                 AND (?3 = '' OR EXISTS (SELECT 1 FROM head_containers c \
                     WHERE c.ref_name = s.ref_name AND c.container_id = s.container_id \
                     AND c.path_meta >= ?3 AND (?4 IS NULL OR c.path_meta < ?4))) \
                 ORDER BY s.symbol_id ASC",
                trigram_and_query(pattern),
            )),
            // Blob payloads are zstd-compressed, so SQL `LIKE` cannot see into them: stream live
            // HEAD blobs row-by-row in `symbol_id` order, decode, and match in Rust (O(1) RAM).
            (None, Some(i)) if prefix.is_empty() => Some((
                i,
                "SELECT b.payload FROM head_symbols s \
                 JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                 WHERE s.ref_name = ?1 AND s.alive = 1 AND ?2 = '' AND ?3 = '' AND ?4 IS NULL \
                 ORDER BY s.symbol_id ASC",
                String::new(),
            )),
            (None, Some(i)) => Some((
                i,
                "SELECT b.payload FROM head_containers c INDEXED BY idx_hc_path \
                 CROSS JOIN head_symbols s INDEXED BY idx_hs_ctr \
                 ON s.ref_name = c.ref_name AND s.container_id = c.container_id \
                 CROSS JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                 WHERE c.ref_name = ?1 AND ?2 = '' AND c.path_meta >= ?3 \
                 AND (?4 IS NULL OR c.path_meta < ?4) AND s.alive = 1 \
                 ORDER BY s.symbol_id ASC",
                String::new(),
            )),
            (None, None) => None,
        };
        if let Some((idx, sql, query)) = plan {
            let hi = Self::prefix_upper_bound(prefix);
            let mut stmt = conn.prepare_cached(sql).map_err(backend)?;
            let mut ov_rows: Vec<SymbolVersion> = Vec::new();
            if let Some(ov) = idx.ov.as_deref() {
                let mut rows = stmt
                    .query(params![ov, query, prefix, hi])
                    .map_err(backend)?;
                while let Some(sv) = Self::next_blob_strict(&mut rows)? {
                    ov_rows.push(sv);
                }
            }
            let masked = Self::masked_ids(&conn, &idx, MASK_SYM)?;
            let mut rows = stmt
                .query(params![idx.key, query, prefix, hi])
                .map_err(backend)?;
            let mut out = Vec::new();
            Self::merge_layers(
                || Self::next_blob_strict(&mut rows),
                ov_rows,
                Self::sym_id_of,
                &masked,
                |sv| {
                    if sv.body.contains(pattern) {
                        out.push(sv);
                    }
                    Ok(out.len() < limit)
                },
            )?;
            return Ok(out);
        }
        if pattern.chars().count() >= 3
            && let Some(hits) = Self::grep_ancestor(&conn, snapshot_id, pattern, prefix, limit)?
        {
            return Ok(hits);
        }
        if !prefix.is_empty() {
            drop(conn);
            let containers = self.list_containers_in_snapshot(snapshot_id, prefix)?;
            let ids = containers.into_iter().map(|c| c.container_id).collect();
            return Ok(self
                .get_container_slice(snapshot_id, &ids)?
                .symbols
                .into_values()
                .filter(|sv| sv.body.contains(pattern))
                .take(limit)
                .collect());
        }
        Self::grep_unindexed_history(&conn, snapshot_id, pattern, limit)
    }

    fn find_container_by_path_prefix(
        &self,
        snapshot_id: &str,
        prefix: &str,
    ) -> Result<Option<ContainerId>, StoreError> {
        let conn = self.read_conn();
        if let Some(idx) = Self::head_idx(&conn, snapshot_id)?
            && let Some(hi) = Self::prefix_upper_bound(prefix)
        {
            return conn
                .prepare_cached(
                    "SELECT c.container_id FROM head_containers c \
                 WHERE c.ref_name = ?1 AND c.path_meta >= ?2 AND c.path_meta < ?3 \
                   AND NOT EXISTS (SELECT 1 FROM head_overlay_masks m \
                                   WHERE m.ov_key = ?4 AND m.kind = ?5 AND m.id = c.container_id) \
                 UNION ALL \
                 SELECT container_id FROM head_containers \
                 WHERE ref_name = ?4 AND path_meta >= ?2 AND path_meta < ?3 LIMIT 1",
                )
                .map_err(backend)?
                .query_row(params![idx.key, prefix, hi, idx.ov, MASK_CTR], |r| r.get(0))
                .optional()
                .map_err(backend);
        }
        Ok(Self::historical_containers(&conn, snapshot_id, prefix, 1)?
            .into_iter()
            .next()
            .map(|c| c.container_id))
    }

    fn get_closure_snapshot(
        &self,
        snapshot_id: &str,
        seed_containers: &BTreeSet<ContainerId>,
    ) -> Result<Snapshot, StoreError> {
        let conn = self.read_conn();
        let head = Self::head_idx(&conn, snapshot_id)?;

        let mut visited: BTreeSet<ContainerId> = seed_containers.clone();
        let mut frontier: Vec<ContainerId> = seed_containers.iter().cloned().collect();
        let mut seen_edge_targets: BTreeSet<SymbolId> = BTreeSet::new();
        let mut containers: BTreeMap<ContainerId, Container> = BTreeMap::new();
        let mut symbols: BTreeMap<SymbolId, SymbolVersion> = BTreeMap::new();

        if let Some(idx) = head {
            // Ultra-fast single-lock prepared-statement closure walk on materialized `head_*` indexes
            // (an overlay's own rows first, then the base rows it does not mask):
            // Zero redundant blob deserializations, zero mutex churn, O(closure) in < 5ms!
            let masked = Self::masked_ids(&conn, &idx, MASK_SYM)?;
            let mut ctr_stmt = conn
                .prepare_cached(
                    "SELECT b.payload FROM head_containers c \
                     JOIN container_blobs b ON b.container_hash = c.container_hash \
                     WHERE c.ref_name = ?1 AND c.container_id = ?2",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut mem_stmt = conn
                .prepare_cached(
                    "SELECT b.payload FROM head_symbols s INDEXED BY idx_hs_ctr \
                     JOIN symbol_blobs b ON b.version_hash = s.version_hash \
                     WHERE s.ref_name = ?1 AND s.container_id = ?2 AND s.alive = 1",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut sym_ctr_stmt = conn
                .prepare_cached(
                    "SELECT container_id FROM head_symbols WHERE ref_name = ?1 AND symbol_id = ?2",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

            while let Some(cid) = frontier.pop() {
                let ctr_key = Self::row_key(&conn, &idx, MASK_CTR, &cid)?;
                let Some(ctr_bytes) = ctr_stmt
                    .query_row(params![ctr_key, cid], |r| r.get::<_, Vec<u8>>(0))
                    .optional()
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?
                else {
                    continue;
                };
                let ctr: Container = decode_blob(&ctr_bytes)?;
                for dep in &ctr.dep_order {
                    if visited.insert(dep.container_id.clone()) {
                        frontier.push(dep.container_id.clone());
                    }
                }
                containers.insert(cid.clone(), ctr);

                let mut members: Vec<SymbolVersion> = Vec::new();
                for (layer, is_base) in idx
                    .ov
                    .as_deref()
                    .map(|ov| (ov, false))
                    .into_iter()
                    .chain(std::iter::once((idx.key.as_str(), true)))
                {
                    let rows = mem_stmt
                        .query_map(params![layer, cid], |r| r.get::<_, Vec<u8>>(0))
                        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
                    for b in rows.flatten() {
                        if let Ok(sv) = decode_blob::<SymbolVersion>(&b)
                            && !(is_base && masked.contains(&sv.symbol_id))
                        {
                            members.push(sv);
                        }
                    }
                }
                for sv in members {
                    for edge in &sv.refs {
                        if edge.kind == EdgeKind::Unresolved
                            || !seen_edge_targets.insert(edge.to.clone())
                        {
                            continue;
                        }
                        let sym_key = Self::row_key(&conn, &idx, MASK_SYM, &edge.to)?;
                        if let Some(target_ctr) = sym_ctr_stmt
                            .query_row(params![sym_key, edge.to], |r| r.get::<_, String>(0))
                            .optional()
                            .unwrap_or(None)
                            && visited.insert(target_ctr.clone())
                        {
                            frontier.push(target_ctr);
                        }
                    }
                    symbols.insert(sv.symbol_id.clone(), sv);
                }
            }
        } else {
            // Historical delta snapshot path: single-lock delta chain resolution
            let chain = Self::delta_chain(&conn, snapshot_id)?;
            let (base_id, deltas) = chain
                .split_last()
                .ok_or_else(|| StoreError::SnapshotNotFound(snapshot_id.to_string()))?;

            let mut base_sym_ctr = conn
                .prepare_cached(
                    "SELECT container_id FROM snapshot_symbols WHERE snapshot_id = ?1 AND symbol_id = ?2",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut delta_sym_ctr = conn
                .prepare_cached(
                    "SELECT container_id FROM snapshot_sym_deltas WHERE snapshot_id = ?1 AND symbol_id = ?2",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

            while let Some(cid) = frontier.pop() {
                let Some(ch) = Self::resolve_ctr_hash(&conn, snapshot_id, &cid)? else {
                    continue;
                };
                let ctr = Self::load_ctr_blob(&conn, &ch)?;
                for dep in &ctr.dep_order {
                    if visited.insert(dep.container_id.clone()) {
                        frontier.push(dep.container_id.clone());
                    }
                }
                containers.insert(cid.clone(), ctr);

                // Collect candidate member symbol_ids from base + deltas
                let mut cand_ids: BTreeSet<SymbolId> = BTreeSet::new();
                {
                    let mut stmt = conn
                        .prepare_cached(
                            "SELECT symbol_id FROM snapshot_symbols WHERE snapshot_id = ?1 AND container_id = ?2",
                        )
                        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
                    for id in stmt
                        .query_map(params![base_id, cid], |r| r.get::<_, String>(0))
                        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?
                        .flatten()
                    {
                        cand_ids.insert(id);
                    }
                }
                for d_sid in deltas {
                    let mut stmt = conn
                        .prepare_cached(
                            "SELECT symbol_id FROM snapshot_sym_deltas WHERE snapshot_id = ?1 AND container_id = ?2",
                        )
                        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
                    for id in stmt
                        .query_map(params![d_sid, cid], |r| r.get::<_, String>(0))
                        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?
                        .flatten()
                    {
                        cand_ids.insert(id);
                    }
                }

                for sid in cand_ids {
                    if let Some(vh) = Self::resolve_sym_hash(&conn, snapshot_id, &sid)? {
                        let sv = Self::load_sym_blob(&conn, &vh)?;
                        if sv.alive && sv.container_id == cid {
                            for edge in &sv.refs {
                                if edge.kind == EdgeKind::Unresolved
                                    || !seen_edge_targets.insert(edge.to.clone())
                                {
                                    continue;
                                }
                                let mut target_ctr: Option<String> = None;
                                for d_sid in deltas {
                                    if let Some(tc) = delta_sym_ctr
                                        .query_row(params![d_sid, edge.to], |r| {
                                            r.get::<_, String>(0)
                                        })
                                        .optional()
                                        .unwrap_or(None)
                                    {
                                        target_ctr = Some(tc);
                                        break;
                                    }
                                }
                                if target_ctr.is_none() {
                                    target_ctr = base_sym_ctr
                                        .query_row(params![base_id, edge.to], |r| {
                                            r.get::<_, String>(0)
                                        })
                                        .optional()
                                        .unwrap_or(None);
                                }
                                if let Some(tc) = target_ctr
                                    && visited.insert(tc.clone())
                                {
                                    frontier.push(tc);
                                }
                            }
                            symbols.insert(sv.symbol_id.clone(), sv);
                        }
                    }
                }
            }
        }

        Ok(Snapshot {
            snapshot_id: snapshot_id.to_string(),
            symbols,
            containers,
        })
    }

    fn record_runtime_edges(
        &mut self,
        edges: &[sace_model::RuntimeEdge],
    ) -> Result<usize, StoreError> {
        self.record_runtime_edges_impl(edges)
    }

    fn runtime_edges_to(
        &self,
        target_id: &str,
    ) -> Result<Vec<sace_model::RuntimeEdge>, StoreError> {
        self.runtime_edges_to_impl(target_id)
    }

    fn runtime_edge_count(&self) -> Result<usize, StoreError> {
        self.runtime_edge_count_impl()
    }

    fn edge_tallies_in_snapshot(
        &self,
        snapshot_id: &str,
    ) -> Result<Vec<sace_engine::ContainerTally>, StoreError> {
        self.edge_tallies_impl(snapshot_id)
    }

    fn unresolved_edges_in_snapshot(
        &self,
        snapshot_id: &str,
        path_prefix: &str,
    ) -> Result<Vec<sace_engine::UnresolvedEdge>, StoreError> {
        self.unresolved_edges_impl(snapshot_id, path_prefix)
    }

    fn supports_delta_commit(&self) -> bool {
        true
    }

    fn record_export_provenance(
        &mut self,
        receipts: &[(SymbolId, VersionHash, ExportProvenance)],
    ) -> Result<(), StoreError> {
        if receipts.is_empty() {
            return Ok(());
        }
        let mut conn = self.conn();
        let tx = conn.transaction().map_err(backend)?;
        {
            let mut stmt = tx
                .prepare_cached(
                    "INSERT INTO export_receipts(symbol_id, version_hash, body_commit, \
                     meta_commit, last_commit) VALUES (?1, ?2, ?3, ?4, ?5) \
                     ON CONFLICT(symbol_id, version_hash) DO UPDATE SET \
                     body_commit = excluded.body_commit, meta_commit = excluded.meta_commit, \
                     last_commit = excluded.last_commit",
                )
                .map_err(backend)?;
            for (sid, vh, p) in receipts {
                stmt.execute(params![
                    sid,
                    vh,
                    p.body_commit,
                    p.meta_commit,
                    p.last_commit
                ])
                .map_err(backend)?;
            }
        }
        tx.commit().map_err(backend)
    }

    fn lookup_export_provenance(
        &self,
        symbol_id: &str,
        version_hash: &str,
    ) -> Result<Option<ExportProvenance>, StoreError> {
        let conn = self.read_conn();
        let mut stmt = conn
            .prepare_cached(
                "SELECT body_commit, meta_commit, last_commit FROM export_receipts \
                 WHERE symbol_id = ?1 AND version_hash = ?2",
            )
            .map_err(backend)?;
        stmt.query_row(params![symbol_id, version_hash], |r| {
            Ok(ExportProvenance {
                body_commit: r.get(0)?,
                meta_commit: r.get(1)?,
                last_commit: r.get(2)?,
            })
        })
        .optional()
        .map_err(backend)
    }

    fn record_git_sha(&mut self, git_sha: &str, commit_id: &str) -> Result<(), StoreError> {
        let sha = sace_engine::normalized_git_sha(git_sha)?;
        Self::record_git_sha_in(&self.conn(), &sha, commit_id)
    }

    fn resolve_git_sha(&self, sha_or_prefix: &str) -> Result<Option<CommitId>, StoreError> {
        let prefix = sha_or_prefix.trim().to_ascii_lowercase();
        if prefix.is_empty() || !prefix.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Ok(None);
        }
        let conn = self.read_conn();
        // Prefix range scan on the primary key (hex never needs LIKE escaping).
        let hi = Self::prefix_upper_bound(&prefix).unwrap_or_else(|| format!("{prefix}~"));
        let mut stmt = conn
            .prepare_cached(
                "SELECT git_sha, commit_id FROM git_commits \
                 WHERE git_sha >= ?1 AND git_sha < ?2 ORDER BY git_sha LIMIT 3",
            )
            .map_err(backend)?;
        let hits: Vec<(String, String)> = stmt
            .query_map(params![prefix, hi], |r| Ok((r.get(0)?, r.get(1)?)))
            .map_err(backend)?
            .collect::<Result<_, _>>()
            .map_err(backend)?;
        match hits.as_slice() {
            [] => Ok(None),
            [(_, cid)] => Ok(Some(cid.clone())),
            many => Err(StoreError::Backend(format!(
                "ambiguous git SHA prefix `{prefix}`: matches {}",
                many.iter()
                    .map(|(sha, _)| sha.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ))),
        }
    }

    fn record_git_ref_cursor(
        &mut self,
        ref_name: &str,
        git_sha: &str,
        commit_id: &str,
    ) -> Result<(), StoreError> {
        let sha = sace_engine::normalized_git_sha(git_sha)?;
        Self::record_git_ref_cursor_in(&self.conn(), ref_name, &sha, commit_id)
    }

    fn get_git_ref_cursor(&self, ref_name: &str) -> Result<Option<(String, CommitId)>, StoreError> {
        self.read_conn()
            .query_row(
                "SELECT git_sha, commit_id FROM git_ref_cursors WHERE ref_name = ?1",
                params![ref_name],
                |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?)),
            )
            .optional()
            .map_err(backend)
    }

    fn commit_delta(
        &mut self,
        ref_name: &str,
        expected_parent_commit: &str,
        parent_snapshot_id: &str,
        new_snapshot_id: SnapshotId,
        commit: Commit,
        delta_symbols: &BTreeMap<SymbolId, SymbolVersion>,
        delta_containers: &BTreeMap<ContainerId, Container>,
    ) -> Result<CommitId, StoreError> {
        self.commit_delta_full(DeltaCommit {
            ref_name,
            expected_parent_commit,
            parent_snapshot_id,
            new_snapshot_id: &new_snapshot_id,
            commit: &commit,
            delta_symbols,
            delta_containers,
            deleted_containers: &BTreeSet::new(),
            pins: CommitPins::NONE,
        })
    }

    fn commit_delta_full(&mut self, delta: DeltaCommit<'_>) -> Result<CommitId, StoreError> {
        // `seq` is the commit generation number the bounded DAG walks rely on (#26).
        sace_engine::dag::check_commit_seq(self, delta.commit)?;
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
            .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        let cid = Self::commit_delta_in_tx(&tx, delta)?;
        tx.commit()
            .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        Ok(cid)
    }

    /// ONE `BEGIN IMMEDIATE ... COMMIT` (#246): the delta commit (or the ref CAS of an
    /// already-stored commit), `git_sha -> commit` and the landed ref's Git cursor. A lost CAS or
    /// any failed write rolls all of it back (the transaction is dropped uncommitted), so the
    /// store never holds a ref ahead of its cursor or a cursor naming an unreachable commit.
    fn commit_git_sync(
        &mut self,
        landing: GitSyncLanding<'_>,
        git_sha: &str,
    ) -> Result<CommitId, StoreError> {
        let sha = sace_engine::normalized_git_sha(git_sha)?;
        if let GitSyncLanding::Delta(delta) = landing {
            sace_engine::dag::check_commit_seq(self, delta.commit)?;
        }
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
            .map_err(backend)?;
        let commit_id = match landing {
            GitSyncLanding::Delta(delta) => Self::commit_delta_in_tx(&tx, delta)?,
            GitSyncLanding::Ref {
                ref_name,
                expected,
                commit_id,
            } => {
                Self::cas_ref_in(&tx, ref_name, expected, commit_id)?;
                commit_id.to_owned()
            }
        };
        Self::record_git_sha_in(&tx, &sha, &commit_id)?;
        Self::record_git_ref_cursor_in(&tx, landing.ref_name(), &sha, &commit_id)?;
        tx.commit().map_err(backend)?;
        Ok(commit_id)
    }
}

impl SqliteStore {
    /// The body of [`ObjectStore::commit_delta_full`] inside the caller's open `IMMEDIATE`
    /// transaction `tx` (committed by the caller, so [`ObjectStore::commit_git_sync`] can add its
    /// Git rows to the same transaction).
    fn commit_delta_in_tx(
        tx: &rusqlite::Transaction<'_>,
        delta: DeltaCommit<'_>,
    ) -> Result<CommitId, StoreError> {
        let DeltaCommit {
            ref_name,
            expected_parent_commit,
            parent_snapshot_id,
            new_snapshot_id,
            commit,
            delta_symbols,
            delta_containers,
            deleted_containers,
            pins,
        } = delta;

        // 1. Atomic CAS check on `refs`
        let current: Option<String> = tx
            .query_row(
                "SELECT commit_id FROM refs WHERE name = ?1",
                params![ref_name],
                |r| r.get(0),
            )
            .optional()
            .map_err(|e| StoreError::RefNotFound(e.to_string()))?;
        if current.as_deref() != Some(expected_parent_commit) {
            return Err(StoreError::CasFailed {
                ref_name: ref_name.to_string(),
                expected: Some(expected_parent_commit.to_string()),
                actual: current,
            });
        }

        // 1b. The committing tx's own pins go with the landing commit (#284): released inside
        //     THIS transaction, so a commit that fails from here on rolls back and keeps them.
        for pin in pins.release {
            tx.prepare_cached("DELETE FROM gc_pins WHERE pin_id = ?1")
                .map_err(backend)?
                .execute(params![pin])
                .map_err(backend)?;
        }

        // 2. Write ONLY the `k` new symbol & container blobs + O(k) delta rows (`SACE.Delta.delta_commit_storage_o_k`)
        let mut blob_keys: BTreeMap<SymbolId, String> = BTreeMap::new();
        {
            let mut sym_blob = tx
                .prepare_cached(
                    "INSERT OR IGNORE INTO symbol_blobs(version_hash, payload) VALUES (?1, ?2)",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut sym_delta = tx
                .prepare_cached(
                    "INSERT OR REPLACE INTO snapshot_sym_deltas(snapshot_id, symbol_id, version_hash, display_name, namespace, container_id, alive) \
                     VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            for (sym_id, sv) in delta_symbols {
                let bytes = encode_blob(sv)?;
                let key = Self::symbol_blob_key(tx, sv)?;
                sym_blob
                    .execute(params![key, bytes])
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
                sym_delta
                    .execute(params![
                        new_snapshot_id,
                        sym_id,
                        key,
                        sv.display_name,
                        sv.namespace,
                        sv.container_id,
                        i64::from(sv.alive)
                    ])
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
                blob_keys.insert(sym_id.clone(), key);
            }

            let mut ctr_blob = tx
                .prepare_cached(
                    "INSERT OR IGNORE INTO container_blobs(container_hash, payload) VALUES (?1, ?2)",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            let mut ctr_delta = tx
                .prepare_cached(
                    "INSERT OR REPLACE INTO snapshot_ctr_deltas(snapshot_id, container_id, container_hash, path_meta) \
                     VALUES (?1, ?2, ?3, ?4)",
                )
                .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            for (ctr_id, ctr) in delta_containers {
                let bytes = encode_blob(ctr)?;
                ctr_blob
                    .execute(params![ctr.container_hash, bytes])
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
                ctr_delta
                    .execute(params![
                        new_snapshot_id,
                        ctr_id,
                        ctr.container_hash,
                        ctr.path_meta
                    ])
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            }
            // Tombstone rows for deleted containers (keep the old `path_meta` for diagnostics).
            for ctr_id in deleted_containers {
                if delta_containers.contains_key(ctr_id) {
                    return Err(StoreError::Backend(format!(
                        "container `{ctr_id}` is both written and deleted in one delta"
                    )));
                }
                let old_path: String = Self::resolve_ctr_hash(tx, parent_snapshot_id, ctr_id)?
                    .map(|ch| Self::load_ctr_blob(tx, &ch).map(|c| c.path_meta))
                    .transpose()?
                    .unwrap_or_default();
                ctr_delta
                    .execute(params![new_snapshot_id, ctr_id, CTR_TOMBSTONE, old_path])
                    .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
            }
        }

        // The `snapshot_sym_deltas` / `snapshot_ctr_deltas` rows above ARE the delta manifest.
        tx.execute(
            "INSERT OR IGNORE INTO snapshots(snapshot_id, parent_snapshot_id, sym_hashes, ctr_hashes) VALUES (?1, ?2, ?3, ?3)",
            params![new_snapshot_id, parent_snapshot_id, EMPTY_MANIFEST],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;

        // 3. Persist Commit + CAS ref
        let cid = commit.commit_id.clone();
        let cjson = serde_json::to_string(commit).map_err(codec_err)?;
        tx.execute(
            "INSERT OR IGNORE INTO commits(commit_id, payload) VALUES (?1, ?2)",
            params![cid, cjson],
        )
        .map_err(|e| StoreError::SnapshotNotFound(e.to_string()))?;
        tx.execute(
            "INSERT INTO refs(name, commit_id) VALUES (?1, ?2) ON CONFLICT(name) DO UPDATE SET commit_id = excluded.commit_id",
            params![ref_name, cid],
        )
        .map_err(|e| StoreError::RefNotFound(e.to_string()))?;

        // 4. Atomically move the HEAD index along (`SACE.Delta.head_index_coherent`) in O(k):
        //    never a full `head_*` copy, whichever refs stay behind (#74, #77).
        //    - The new snapshot is already materialized (another ref sits there): share it.
        //    - Pre-#74 per-ref copies at the parent: take one (the ref's own if any), the rest
        //      stay; overlays over the taken copy move to a remaining one.
        //    - `PRIMARY_REF` does not stay behind: the parent's materialized index advances in
        //      place. Overlays over it adopt the pre-images first, and refs left at the parent
        //      (or, #284, a pin other than the committing tx's own) get ONE overlay holding
        //      exactly those pre-images, shared by every pin on the parent.
        //    - `PRIMARY_REF` stays behind (a branch diverges from `main`): unless an overlay
        //      already serves the new snapshot, the branch gets an O(k) overlay over the index.
        //    - The parent is served by an overlay: it moves along (copied first when other refs
        //      or foreign pins stay behind on it); one that outgrew its base is materialized.
        //    - The parent has no index (legacy database): materialize the new snapshot.
        let parent_keys = Self::index_keys_at(tx, parent_snapshot_id)?;
        let left_behind = Self::refs_at_snapshot(tx, parent_snapshot_id)?;
        let parent_pinned = Self::foreign_pin_on(tx, parent_snapshot_id, pins)?;
        if !Self::index_keys_at(tx, new_snapshot_id)?.is_empty() {
            // Shared in O(1).
        } else if let [first, .., last] = parent_keys.as_slice() {
            let taken = parent_keys
                .iter()
                .find(|k| k.as_str() == ref_name)
                .unwrap_or(last);
            let keep = if taken == first { last } else { first };
            tx.execute(
                "UPDATE head_overlays SET base_key = ?2 WHERE base_key = ?1",
                params![taken, keep],
            )
            .map_err(backend)?;
            Self::apply_delta_to_head_in_tx(
                tx,
                taken,
                parent_snapshot_id,
                new_snapshot_id,
                delta_symbols,
                delta_containers,
                deleted_containers,
                &blob_keys,
            )?;
        } else if let [key] = parent_keys.as_slice()
            && !left_behind.contains(PRIMARY_REF)
        {
            let stayer = match left_behind.iter().next() {
                Some(stayer) => Some(stayer.as_str()),
                None if parent_pinned && !Self::overlay_serves(tx, parent_snapshot_id)? => {
                    Some(PIN_OVERLAY_KEY)
                }
                None => None,
            };
            if let Some(stayer) = stayer {
                let ov = Self::fresh_index_key(tx, stayer)?;
                Self::register_overlay_in_tx(tx, &ov, key, parent_snapshot_id)?;
            }
            Self::rebase_overlays_in_tx(
                tx,
                key,
                delta_symbols,
                delta_containers,
                deleted_containers,
            )?;
            Self::apply_delta_to_head_in_tx(
                tx,
                key,
                parent_snapshot_id,
                new_snapshot_id,
                delta_symbols,
                delta_containers,
                deleted_containers,
                &blob_keys,
            )?;
        } else if Self::head_idx(tx, new_snapshot_id)?.is_some() {
            // An overlay already serves the new snapshot: shared in O(1).
        } else if let Some(HeadIdx { key: base, ov }) = Self::head_idx(tx, parent_snapshot_id)? {
            let target = match ov {
                Some(ov) if left_behind.is_empty() && !parent_pinned => ov,
                ov => {
                    let target = Self::fresh_index_key(tx, ref_name)?;
                    Self::register_overlay_in_tx(tx, &target, &base, new_snapshot_id)?;
                    if let Some(ov) = ov {
                        Self::copy_overlay_in_tx(tx, &ov, &target, &base)?;
                    }
                    target
                }
            };
            Self::register_overlay_in_tx(tx, &target, &base, new_snapshot_id)?;
            Self::apply_delta_to_overlay_in_tx(
                tx,
                &target,
                &base,
                delta_symbols,
                delta_containers,
                deleted_containers,
                &blob_keys,
            )?;
            Self::materialize_large_overlay_in_tx(tx, &target, &base, new_snapshot_id)?;
        } else {
            let key = Self::fresh_index_key(tx, ref_name)?;
            Self::rebuild_head_index_in_tx(tx, &key, new_snapshot_id)?;
        }
        Self::prune_head_indexes_in_tx(tx, Dedupe::At(parent_snapshot_id))?;
        Ok(cid)
    }

    /// The body of [`ObjectStore::cas_ref`] inside the caller's open `IMMEDIATE` transaction.
    fn cas_ref_in(
        tx: &rusqlite::Transaction<'_>,
        name: &str,
        expected: Option<&str>,
        new_commit: &str,
    ) -> Result<(), StoreError> {
        let current: Option<String> = tx
            .query_row(
                "SELECT commit_id FROM refs WHERE name = ?1",
                params![name],
                |r| r.get(0),
            )
            .optional()
            .map_err(|e| StoreError::RefNotFound(e.to_string()))?;

        if current.as_deref() != expected {
            return Err(StoreError::CasFailed {
                ref_name: name.to_string(),
                expected: expected.map(ToString::to_string),
                actual: current,
            });
        }

        let old_head = match current.as_deref() {
            Some(cid) => Self::commit_snapshot(tx, cid)?,
            None => None,
        };
        tx.execute(
            "INSERT INTO refs(name, commit_id) VALUES (?1, ?2) ON CONFLICT(name) DO UPDATE SET commit_id = excluded.commit_id",
            params![name, new_commit],
        )
        .map_err(|e| StoreError::RefNotFound(e.to_string()))?;

        // Synchronize materialized HEAD indexes (`head_symbols`, `head_containers`, `head_edges`,
        // FTS5), shared zero-copy by every ref at the same snapshot (#74).
        if let Some(new_head) = Self::commit_snapshot(tx, new_commit)? {
            Self::repoint_head_index_in_tx(tx, name, old_head.as_deref(), &new_head)?;
        }

        Ok(())
    }

    /// One-time cleanup of the pre-#246 `sync_from_git` recovery rows: `git_ref_cursors` entries
    /// keyed `\0sace.git-sync:<commit>:<ref>`, written before every Git-sync CAS and never
    /// collected. Git syncs now land atomically ([`ObjectStore::commit_git_sync`]) and never write
    /// such a row. A leftover whose commit is still its ref's HEAD while the ref's cursor lags (a
    /// crash between the old CAS and its cursor write) is promoted to that cursor first, exactly
    /// as the old lazy recovery would have; every leftover is then deleted. Idempotent and O(1)
    /// once clean.
    fn retire_legacy_git_sync_intents(conn: &mut Connection) -> Result<(), StoreError> {
        const PREFIX: &str = "\0sace.git-sync:";
        let tx = conn
            .transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)
            .map_err(backend)?;
        let legacy: Vec<(String, String, String)> = {
            // `ref_name` is never NUL-prefixed otherwise; compare bytes so no SQL text function
            // ever sees the embedded NUL.
            let mut stmt = tx
                .prepare(
                    "SELECT ref_name, git_sha, commit_id FROM git_ref_cursors \
                     WHERE substr(CAST(ref_name AS BLOB), 1, 1) = X'00'",
                )
                .map_err(backend)?;
            stmt.query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
                .map_err(backend)?
                .collect::<Result<_, _>>()
                .map_err(backend)?
        };
        for (key, sha, commit) in &legacy {
            let Some((intent_commit, ref_name)) = key
                .strip_prefix(PREFIX)
                .and_then(|rest| rest.split_once(':'))
            else {
                continue;
            };
            if intent_commit != commit {
                continue;
            }
            let head: Option<String> = tx
                .query_row(
                    "SELECT commit_id FROM refs WHERE name = ?1",
                    params![ref_name],
                    |r| r.get(0),
                )
                .optional()
                .map_err(backend)?;
            let cursor: Option<String> = tx
                .query_row(
                    "SELECT commit_id FROM git_ref_cursors WHERE ref_name = ?1",
                    params![ref_name],
                    |r| r.get(0),
                )
                .optional()
                .map_err(backend)?;
            if head.as_deref() == Some(commit.as_str())
                && cursor.is_some()
                && cursor.as_deref() != Some(commit.as_str())
            {
                Self::record_git_sha_in(&tx, sha, commit)?;
                Self::record_git_ref_cursor_in(&tx, ref_name, sha, commit)?;
            }
        }
        for (key, _, _) in &legacy {
            tx.execute(
                "DELETE FROM git_ref_cursors WHERE ref_name = ?1",
                params![key],
            )
            .map_err(backend)?;
        }
        tx.commit().map_err(backend)?;
        Ok(())
    }

    /// Upsert `git_sha` (normalized) -> `commit_id` on `conn` (a connection or open transaction).
    fn record_git_sha_in(conn: &Connection, sha: &str, commit_id: &str) -> Result<(), StoreError> {
        conn.execute(
            "INSERT INTO git_commits(git_sha, commit_id) VALUES (?1, ?2) \
             ON CONFLICT(git_sha) DO UPDATE SET commit_id = excluded.commit_id",
            params![sha, commit_id],
        )
        .map_err(backend)?;
        Ok(())
    }

    /// Upsert the Git cursor of `ref_name` on `conn` (a connection or open transaction).
    fn record_git_ref_cursor_in(
        conn: &Connection,
        ref_name: &str,
        sha: &str,
        commit_id: &str,
    ) -> Result<(), StoreError> {
        conn.execute(
            "INSERT INTO git_ref_cursors(ref_name, git_sha, commit_id) VALUES (?1, ?2, ?3) \
             ON CONFLICT(ref_name) DO UPDATE SET git_sha = excluded.git_sha, \
             commit_id = excluded.commit_id",
            params![ref_name, sha, commit_id],
        )
        .map_err(backend)?;
        Ok(())
    }
}

/// Serialize heavy multi-thousand-symbol stress tests against the `< 20 ms` graph-audit latency
/// test so 2-vCPU CI runners do not starve the latency measurement.
#[cfg(test)]
pub(crate) static HEAVY_TEST_LOCK: Mutex<()> = Mutex::new(());

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decode_blob_rejects_huge_declared_frame_size_without_oom() {
        // Reproducer discovered by `fuzz/fuzz_targets/fuzz_zstd_blob_decode.rs`:
        // `ZSTD` + zstd magic + single-segment header declaring 2^62 bytes + empty raw block.
        let corrupt: &[u8] = &[
            0x5a, 0x53, 0x54, 0x44, 0x28, 0xb5, 0x2f, 0xfd, 0xe0, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x40, 0x01, 0x00, 0x00,
        ];
        let err = decode_blob::<serde_json::Value>(corrupt).unwrap_err();
        assert!(
            err.to_string().contains("exceeding"),
            "expected cap error, got: {err}"
        );
    }
}

/// Read-only WAL connections a file-backed [`SqliteStore::open`] pools for concurrent reads.
pub const DEFAULT_READ_POOL_SIZE: usize = 4;

/// Bounded pool of read-only WAL connections, one `Mutex` per slot, leased round-robin with
/// `try_lock` (blocking on the rotating slot only when every slot is busy). Read-only
/// `ObjectStore` calls run on these in parallel instead of queueing behind the writer
/// connection's mutex. Empty for `:memory:` databases, which a second connection cannot share:
/// every read then uses the writer connection, exactly as before the pool existed.
struct ReadPool {
    slots: Vec<Mutex<Connection>>,
    next: std::sync::atomic::AtomicUsize,
}

impl ReadPool {
    fn disabled() -> Self {
        Self {
            slots: Vec::new(),
            next: std::sync::atomic::AtomicUsize::new(0),
        }
    }

    /// Open `size` `SQLITE_OPEN_READ_ONLY` connections to the (already WAL-initialized) file.
    fn open(path: &Path, size: usize) -> Result<Self, StoreError> {
        let flags = rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY
            | rusqlite::OpenFlags::SQLITE_OPEN_NO_MUTEX
            | rusqlite::OpenFlags::SQLITE_OPEN_URI;
        let mut slots = Vec::with_capacity(size);
        for _ in 0..size {
            let conn = Connection::open_with_flags(path, flags).map_err(backend)?;
            conn.busy_timeout(std::time::Duration::from_secs(10))
                .map_err(backend)?;
            conn.execute_batch(
                r"
                PRAGMA query_only = ON;
                PRAGMA temp_store = MEMORY;
                PRAGMA cache_size = -16000;
                PRAGMA mmap_size = 268435456;
                ",
            )
            .map_err(backend)?;
            check_schema_version(&conn)?;
            slots.push(Mutex::new(conn));
        }
        Ok(Self {
            slots,
            next: std::sync::atomic::AtomicUsize::new(0),
        })
    }

    fn len(&self) -> usize {
        self.slots.len()
    }

    /// Lease the first free slot starting at a rotating index, else block on that index.
    /// `None` when the pool is empty.
    fn lease(&self) -> Option<MutexGuard<'_, Connection>> {
        let n = self.slots.len();
        if n == 0 {
            return None;
        }
        let start = self.next.fetch_add(1, std::sync::atomic::Ordering::Relaxed) % n;
        for k in 0..n {
            let Some(slot) = self.slots.get((start + k) % n) else {
                continue;
            };
            match slot.try_lock() {
                Ok(guard) => return Some(guard),
                Err(std::sync::TryLockError::Poisoned(p)) => return Some(p.into_inner()),
                Err(std::sync::TryLockError::WouldBlock) => {}
            }
        }
        self.slots.get(start).map(lock)
    }
}

/// A connection leased for ONE read-only `ObjectStore` call.
///
/// A pooled lease runs inside one deferred read transaction, so every statement of the call sees
/// the SAME WAL snapshot: a `head_refs_synced` check and the `head_*` queries it guards can never
/// straddle a concurrent commit. Dropping the lease ends that transaction. A writer-connection
/// lease (`:memory:`, or `BEGIN` failed) uses autocommit, serialized by the writer mutex.
struct ReadConn<'a> {
    guard: MutexGuard<'a, Connection>,
    in_read_tx: bool,
}

impl std::ops::Deref for ReadConn<'_> {
    type Target = Connection;

    fn deref(&self) -> &Connection {
        &self.guard
    }
}

impl Drop for ReadConn<'_> {
    fn drop(&mut self) {
        if self.in_read_tx {
            // A read-only transaction has nothing to persist. If ending it fails, the next lease
            // of this slot sees `!is_autocommit()` and rolls it back before reuse.
            let _ = self.guard.execute_batch("ROLLBACK");
        }
    }
}

#[cfg(test)]
mod read_pool_tests {
    //! 16 reader threads on ONE pooled store race a writer (its own store on the same WAL file)
    //! that advances `main` through a fixed snapshot sequence with O(k) `commit_delta_full`.
    //! Every answer must equal the one an in-memory store (writer connection only, the pre-pool
    //! code path) gave for that snapshot while it was HEAD; any `Err` (e.g. `SQLITE_BUSY`) fails.

    use super::*;
    use sace_model::{Contract, DependencyEdge};
    use std::sync::atomic::{AtomicUsize, Ordering};

    const STEPS: usize = 12;
    const CONTAINERS: usize = 3;
    const PER_CONTAINER: usize = 6;
    const READERS: usize = 16;
    const ROUNDS: usize = 40;
    const TARGET: &str = "sym_target";

    fn ctr_id(c: usize) -> String {
        format!("ctr_c{c}")
    }

    fn make_sym(
        symbol_id: String,
        container_id: String,
        name: &str,
        body: String,
        refs: BTreeSet<DependencyEdge>,
        rank: u64,
    ) -> SymbolVersion {
        let mut sv = SymbolVersion {
            symbol_id,
            alive: true,
            language: "rust".into(),
            kind: "function".into(),
            display_name: name.into(),
            namespace: "value".into(),
            container_id,
            parent_id: None,
            visibility: "pub".into(),
            body,
            doc: String::new(),
            contract: Contract::new("rust", format!("fn {name}();")),
            refs,
            order_rank: rank,
            body_hash: String::new(),
            version_hash: String::new(),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        };
        sv.rehash();
        sv
    }

    /// Step `step`: a third of the helpers call `target` (rotating), one helper is renamed and
    /// every body carries a step-specific marker, so each snapshot answers differently.
    fn snapshot_at(step: usize) -> Snapshot {
        let mut symbols = BTreeMap::new();
        let mut containers = BTreeMap::new();
        let mut rank = 0u64;
        for c in 0..CONTAINERS {
            let mut ctr =
                Container::new(ctr_id(c), "rust", "module", format!("src/c{c}.rs"), false);
            if c == 0 {
                let t = make_sym(
                    TARGET.into(),
                    ctr_id(0),
                    "target",
                    "fn target() {}".into(),
                    BTreeSet::new(),
                    rank,
                );
                rank += 1;
                ctr.members.push(t.symbol_id.clone());
                symbols.insert(t.symbol_id.clone(), t);
            }
            for k in 0..PER_CONTAINER {
                let idx = c * PER_CONTAINER + k;
                let calls = (idx + step).is_multiple_of(3);
                let name = if idx == step % (CONTAINERS * PER_CONTAINER) {
                    format!("renamed_helper_{step}")
                } else {
                    format!("helper_{idx}")
                };
                let mut refs = BTreeSet::new();
                if calls {
                    refs.insert(DependencyEdge {
                        to: TARGET.into(),
                        kind: EdgeKind::Calls,
                    });
                }
                let body = format!(
                    "fn {name}() {{ step_{step}_marker(); {}}}",
                    if calls { "target(); " } else { "" }
                );
                let sv = make_sym(format!("sym_c{c}_f{k}"), ctr_id(c), &name, body, refs, rank);
                rank += 1;
                ctr.members.push(sv.symbol_id.clone());
                symbols.insert(sv.symbol_id.clone(), sv);
            }
            ctr.rehash();
            containers.insert(ctr.container_id.clone(), ctr);
        }
        Snapshot::from_maps(symbols, containers)
    }

    /// Commit `snaps[step]` on top of `parent` (the commit of `snaps[step - 1]`) via the O(k)
    /// production delta path.
    fn commit_step(
        store: &mut SqliteStore,
        snaps: &[Snapshot],
        step: usize,
        parent: &str,
    ) -> CommitId {
        let (old, new) = (&snaps[step - 1], &snaps[step]);
        let delta_symbols: BTreeMap<SymbolId, SymbolVersion> = new
            .symbols
            .iter()
            .filter(|(id, sv)| {
                old.symbols.get(*id).map(|o| &o.version_hash) != Some(&sv.version_hash)
            })
            .map(|(id, sv)| (id.clone(), sv.clone()))
            .collect();
        let delta_containers: BTreeMap<ContainerId, Container> = new
            .containers
            .iter()
            .filter(|(id, c)| {
                old.containers.get(*id).map(|o| &o.container_hash) != Some(&c.container_hash)
            })
            .map(|(id, c)| (id.clone(), c.clone()))
            .collect();
        let commit = Commit::new(
            vec![parent.to_string()],
            new.snapshot_id.clone(),
            "writer",
            step as u64,
            delta_symbols.keys().cloned().collect(),
        );
        store
            .commit_delta_full(DeltaCommit {
                ref_name: "main",
                expected_parent_commit: parent,
                parent_snapshot_id: &old.snapshot_id,
                new_snapshot_id: &new.snapshot_id,
                commit: &commit,
                delta_symbols: &delta_symbols,
                delta_containers: &delta_containers,
                deleted_containers: &BTreeSet::new(),
                pins: CommitPins::NONE,
            })
            .unwrap()
    }

    #[derive(Debug, PartialEq, Eq)]
    struct Answers {
        exact: Vec<SymbolId>,
        bm25: BTreeSet<SymbolId>,
        callers: BTreeSet<SymbolId>,
        grep: Vec<SymbolId>,
        first_body: Option<String>,
        container_paths: Vec<String>,
        unresolved: (usize, usize),
    }

    fn answers(store: &SqliteStore, sid: &str) -> Result<Answers, StoreError> {
        let ids = |v: Vec<SymbolVersion>| v.into_iter().map(|s| s.symbol_id).collect::<Vec<_>>();
        Ok(Answers {
            exact: ids(store.search_symbols_in_snapshot(sid, "helper", 100)?),
            bm25: store
                .search_symbols_bm25_in_snapshot(sid, "helper", &SearchFilter::new(100))?
                .into_iter()
                .map(|s| s.symbol.symbol_id)
                .collect(),
            callers: store.reverse_callers_in_snapshot(sid, TARGET)?,
            grep: ids(store.grep_in_snapshot(sid, "_marker", 100)?),
            first_body: store
                .get_symbol_in_snapshot(sid, "sym_c0_f0")?
                .map(|s| s.body),
            container_paths: store
                .list_containers_in_snapshot(sid, "")?
                .into_iter()
                .map(|c| c.path_meta)
                .collect(),
            unresolved: store.unresolved_edge_stats_in_snapshot(sid, "target")?,
        })
    }

    fn temp_db(name: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("sace-read-pool-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(name);
        for suffix in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{suffix}", path.display()));
        }
        path
    }

    #[test]
    fn pool_is_sized_per_backing_and_read_only() {
        assert_eq!(SqliteStore::open_in_memory(0).unwrap().read_pool_size(), 0);
        assert_eq!(
            SqliteStore::open(":memory:", 0).unwrap().read_pool_size(),
            0
        );
        let path = temp_db("sizes.sace.db");
        let store = SqliteStore::open(&path, 0).unwrap();
        assert_eq!(store.read_pool_size(), DEFAULT_READ_POOL_SIZE);
        assert_eq!(
            SqliteStore::open_with_pool(&path, 0, 0)
                .unwrap()
                .read_pool_size(),
            0
        );
        let conn = store.read_conn();
        assert!(
            conn.execute("DELETE FROM refs", []).is_err(),
            "pooled connections are query_only"
        );
    }

    #[test]
    fn sixteen_pooled_readers_race_a_writer_without_busy_or_inconsistency() {
        let _guard = HEAVY_TEST_LOCK
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let snaps: Vec<Snapshot> = (0..=STEPS).map(snapshot_at).collect();

        // Oracle: the writer-connection path, answers recorded while each snapshot is HEAD.
        let mut oracle = SqliteStore::open_in_memory(0).unwrap();
        let mut commits = vec![oracle.ensure_root(snaps[0].clone(), "main").unwrap()];
        let mut expected = vec![answers(&oracle, &snaps[0].snapshot_id).unwrap()];
        for step in 1..=STEPS {
            let cid = commit_step(&mut oracle, &snaps, step, &commits[step - 1]);
            commits.push(cid);
            expected.push(answers(&oracle, &snaps[step].snapshot_id).unwrap());
        }
        // Precondition: HEAD-index and historical paths agree, so a reader may hit either.
        for (step, snap) in snaps.iter().enumerate() {
            assert_eq!(
                answers(&oracle, &snap.snapshot_id).unwrap(),
                expected[step],
                "step {step}"
            );
        }
        assert!(
            expected.windows(2).all(|w| w[0] != w[1]),
            "every step must answer differently"
        );

        let path = temp_db("race.sace.db");
        let mut writer = SqliteStore::open_with_pool(&path, 0, 0).unwrap();
        assert_eq!(
            writer.ensure_root(snaps[0].clone(), "main").unwrap(),
            commits[0]
        );
        let readers = SqliteStore::open_with_pool(&path, 0, 4).unwrap();
        assert_eq!(readers.read_pool_size(), 4);

        let published = AtomicUsize::new(0);
        let checks = AtomicUsize::new(0);
        let finished = AtomicUsize::new(0);
        let failures: Mutex<Vec<String>> = Mutex::new(Vec::new());
        let head_of = |cid: &str| commits.iter().position(|c| c == cid);
        std::thread::scope(|s| {
            let (published, checks, finished, snaps, commits) =
                (&published, &checks, &finished, &snaps, &commits);
            s.spawn(move || {
                for step in 1..=STEPS {
                    // Interleave: let the readers make progress against every HEAD.
                    while checks.load(Ordering::Acquire) < step * READERS * 2
                        && finished.load(Ordering::Acquire) < READERS
                    {
                        std::thread::yield_now();
                    }
                    let cid = commit_step(&mut writer, snaps, step, &commits[step - 1]);
                    assert_eq!(cid, commits[step]);
                    published.store(step, Ordering::Release);
                }
            });
            for t in 0..READERS {
                let (readers, expected, failures, head_of) =
                    (&readers, &expected, &failures, &head_of);
                s.spawn(move || {
                    for round in 0..ROUNDS {
                        let hi = published.load(Ordering::Acquire);
                        let step = (t * 7 + round * 3) % (hi + 1);
                        let fail = |msg: String| lock(failures).push(msg);
                        match answers(readers, &snaps[step].snapshot_id) {
                            Ok(got) if got == expected[step] => {}
                            Ok(got) => {
                                fail(format!("reader {t} round {round} step {step}: {got:?}"));
                            }
                            Err(e) => fail(format!("reader {t} round {round} step {step}: {e}")),
                        }
                        // HEAD-following read: resolve `main` then query its snapshot.
                        let head = readers
                            .get_ref("main")
                            .and_then(|cid| readers.get_commit(&cid));
                        match head.map(|c| (head_of(&c.commit_id), c.snapshot_id)) {
                            Ok((Some(i), sid)) => match answers(readers, &sid) {
                                Ok(got) if got == expected[i] => {}
                                Ok(got) => fail(format!("reader {t} HEAD step {i}: {got:?}")),
                                Err(e) => fail(format!("reader {t} HEAD step {i}: {e}")),
                            },
                            Ok((None, sid)) => {
                                fail(format!("reader {t}: unknown HEAD snapshot {sid}"));
                            }
                            Err(e) => fail(format!("reader {t}: HEAD lookup: {e}")),
                        }
                        checks.fetch_add(1, Ordering::AcqRel);
                    }
                    finished.fetch_add(1, Ordering::AcqRel);
                });
            }
        });

        let failures = failures.into_inner().unwrap();
        assert!(
            failures.is_empty(),
            "{} failures, first: {:?}",
            failures.len(),
            failures.first()
        );
        assert_eq!(checks.load(Ordering::Acquire), READERS * ROUNDS);
        assert_eq!(published.load(Ordering::Acquire), STEPS);
        assert_eq!(readers.get_ref("main").unwrap(), commits[STEPS]);
    }

    /// The invariant the pooled read transaction exists for: every statement of ONE lease sees the
    /// same WAL snapshot, so a `head_refs_synced` check and the `head_*` query it guards cannot
    /// straddle a commit. Without the per-lease `BEGIN`, the second check below sees step 1.
    #[test]
    fn a_lease_pins_one_wal_snapshot_across_a_concurrent_commit() {
        let snaps: Vec<Snapshot> = (0..=1).map(snapshot_at).collect();
        let (s0, s1) = (&snaps[0].snapshot_id, &snaps[1].snapshot_id);
        let path = temp_db("pin.sace.db");
        let mut writer = SqliteStore::open_with_pool(&path, 0, 0).unwrap();
        let root = writer.ensure_root(snaps[0].clone(), "main").unwrap();
        let readers = SqliteStore::open_with_pool(&path, 0, 1).unwrap();

        let lease = readers.read_conn();
        let synced = |c: &Connection, sid: &str| SqliteStore::find_synced_head_ref(c, sid);
        assert_eq!(synced(&lease, s0).as_deref(), Some("main"));
        let next = commit_step(&mut writer, &snaps, 1, &root);
        assert_eq!(
            synced(&lease, s0).as_deref(),
            Some("main"),
            "lease must keep its snapshot"
        );
        assert_eq!(synced(&lease, s1), None);
        drop(lease);

        let lease = readers.read_conn();
        assert_eq!(
            synced(&lease, s1).as_deref(),
            Some("main"),
            "a new lease sees the commit"
        );
        assert_eq!(synced(&lease, s0), None);
        drop(lease);
        assert_eq!(readers.get_ref("main").unwrap(), next);
    }
}

pub mod dep_index;
pub mod durable_tx;
mod graph_health;
mod test_gate;
pub use test_gate::TestGateCheck;

#[cfg(test)]
mod delete_ref_tests {
    //! `delete_ref` removes the ref AND every materialized per-ref HEAD index row (issue #7).

    use super::*;
    use sace_model::{Contract, DependencyEdge};

    /// Every table keyed by `ref_name` that `delete_ref` must purge.
    const PER_REF_TABLES: [&str; 10] = [
        "head_refs_synced",
        "head_symbols",
        "head_containers",
        "head_edges",
        "head_symbols_fts",
        "head_bodies_fts_synced",
        "head_bodies_fts_ids",
        "head_search_fts_synced",
        "head_search_fts_ids",
        "head_unresolved_edges",
    ];

    fn rows(store: &SqliteStore, ref_name: &str) -> BTreeMap<&'static str, i64> {
        let conn = store.conn();
        PER_REF_TABLES
            .iter()
            .map(|t| {
                let n = conn
                    .query_row(
                        &format!("SELECT COUNT(*) FROM {t} WHERE ref_name = ?1"),
                        params![ref_name],
                        |r| r.get(0),
                    )
                    .unwrap();
                (*t, n)
            })
            .collect()
    }

    fn root() -> Snapshot {
        let mut sv = SymbolVersion {
            symbol_id: "sym_alpha".into(),
            alive: true,
            language: "rust".into(),
            kind: "function".into(),
            display_name: "alpha_fn".into(),
            namespace: "value".into(),
            container_id: "ctr_a".into(),
            parent_id: None,
            visibility: "pub".into(),
            body: "fn alpha_fn() { beta_fn(); }".into(),
            doc: String::new(),
            contract: Contract::new("rust", "fn alpha_fn();"),
            refs: BTreeSet::from([DependencyEdge {
                to: "beta_fn".into(),
                kind: EdgeKind::Unresolved,
            }]),
            order_rank: 0,
            body_hash: String::new(),
            version_hash: String::new(),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        };
        sv.rehash();
        let mut ctr = Container::new("ctr_a", "rust", "module", "src/a.rs", false);
        ctr.members.push(sv.symbol_id.clone());
        ctr.rehash();
        Snapshot::from_maps(
            BTreeMap::from([(sv.symbol_id.clone(), sv)]),
            BTreeMap::from([(ctr.container_id.clone(), ctr)]),
        )
    }

    #[test]
    fn delete_ref_drops_the_ref_and_every_per_ref_head_index_row() {
        let mut store = SqliteStore::open_in_memory(4).unwrap();
        let commit = store.ensure_root(root(), "main").unwrap();
        let main_before = rows(&store, "main");
        assert_eq!(main_before["head_refs_synced"], 1, "{main_before:?}");
        assert!(main_before["head_symbols"] >= 1, "{main_before:?}");

        // A branch at main's HEAD shares main's index (#74): it owns no row at all.
        store.cas_ref("proto/x", None, commit.clone()).unwrap();
        assert!(rows(&store, "proto/x").values().all(|n| *n == 0));
        assert_eq!(rows(&store, "main"), main_before);

        // A database written before #74 holds a full per-branch copy: `delete_ref` purges it.
        let snap = store.get_commit(&commit).unwrap().snapshot_id;
        {
            let mut conn = store.conn();
            let tx = conn.transaction().unwrap();
            SqliteStore::rebuild_head_index_in_tx(&tx, "proto/x", &snap).unwrap();
            tx.commit().unwrap();
        }
        assert_eq!(
            rows(&store, "proto/x"),
            main_before,
            "a complete legacy copy"
        );

        assert_eq!(store.delete_ref("proto/x").unwrap(), commit);
        let after = rows(&store, "proto/x");
        assert!(after.values().all(|n| *n == 0), "leaked rows: {after:?}");
        assert_eq!(
            rows(&store, "main"),
            main_before,
            "main's indexes untouched"
        );
        assert!(matches!(
            store.get_ref("proto/x"),
            Err(StoreError::RefNotFound(_))
        ));
        assert!(!store.list_refs().contains_key("proto/x"));
        assert!(matches!(
            store.delete_ref("proto/x"),
            Err(StoreError::RefNotFound(_))
        ));

        // Re-created under the same name, the branch shares main's index again.
        store.cas_ref("proto/x", None, commit).unwrap();
        assert!(rows(&store, "proto/x").values().all(|n| *n == 0));
        assert_eq!(rows(&store, "main"), main_before);

        // Deleting the LAST ref at a snapshot purges its shared index.
        store.delete_ref("main").unwrap();
        store.delete_ref("proto/x").unwrap();
        let gone = rows(&store, "main");
        assert!(gone.values().all(|n| *n == 0), "leaked rows: {gone:?}");
    }
}

#[cfg(test)]
mod shared_head_index_tests {
    //! Zero-copy HEAD index sharing across refs (issue #74) and O(k) overlays for diverged refs
    //! (issue #77): forking a branch copies no `head_*` row, a branch's first commit writes only
    //! its delta, every ref-HEAD snapshot keeps exactly one index (none once no ref or overlay
    //! needs it), and every read on every ref equals an independent single-ref oracle store.

    use super::*;
    use sace_model::{Contract, DependencyEdge};

    const SYMBOLS: usize = 2_000;
    const PER_CONTAINER: usize = 50;
    const BRANCHES: [&str; 5] = ["b0", "b1", "b2", "b3", "b4"];
    const TARGET: &str = "sym_00000";

    /// `SYMBOLS` symbols (a third call `TARGET`); the ones in `changed` are renamed to
    /// `variant_{variant}_fn_{i}`, stop calling `TARGET` and carry a variant-specific marker.
    fn snapshot(variant: &str, changed: &[usize]) -> Snapshot {
        let mut symbols = BTreeMap::new();
        let mut containers: BTreeMap<ContainerId, Container> = BTreeMap::new();
        for i in 0..SYMBOLS {
            let cid = format!("ctr_{:03}", i / PER_CONTAINER);
            let edited = changed.contains(&i);
            let name = if edited {
                format!("variant_{variant}_fn_{i}")
            } else {
                format!("helper_fn_{i}")
            };
            let calls = i > 0 && !edited && i % 3 == 0;
            let refs = if calls {
                BTreeSet::from([DependencyEdge {
                    to: TARGET.into(),
                    kind: EdgeKind::Calls,
                }])
            } else {
                BTreeSet::from([DependencyEdge {
                    to: format!("missing_{}", i % 7),
                    kind: EdgeKind::Unresolved,
                }])
            };
            let body = if edited {
                format!("fn {name}() {{ variant_{variant}_marker(); }}")
            } else if calls {
                format!("fn {name}() {{ helper_fn_0(); }}")
            } else {
                format!("fn {name}() {{}}")
            };
            let mut sv = SymbolVersion {
                symbol_id: format!("sym_{i:05}"),
                alive: true,
                language: "rust".into(),
                kind: "function".into(),
                display_name: name.clone(),
                namespace: "value".into(),
                container_id: cid.clone(),
                parent_id: None,
                visibility: "pub".into(),
                body,
                doc: String::new(),
                contract: Contract::new("rust", format!("fn {name}();")),
                refs,
                order_rank: i as u64,
                body_hash: String::new(),
                version_hash: String::new(),
                body_commit: String::new(),
                meta_commit: String::new(),
                last_commit: String::new(),
                sym_ver: 0,
                source_line: None,
            };
            sv.rehash();
            containers
                .entry(cid.clone())
                .or_insert_with(|| {
                    Container::new(
                        cid.clone(),
                        "rust",
                        "module",
                        format!("src/{cid}.rs"),
                        false,
                    )
                })
                .members
                .push(sv.symbol_id.clone());
            symbols.insert(sv.symbol_id.clone(), sv);
        }
        for ctr in containers.values_mut() {
            ctr.rehash();
        }
        Snapshot::from_maps(symbols, containers)
    }

    /// Commit `new` on `ref_name` (HEAD `parent`, at `old`) via the production O(k) delta path.
    fn commit_on(
        store: &mut SqliteStore,
        ref_name: &str,
        parent: &str,
        old: &Snapshot,
        new: &Snapshot,
    ) -> CommitId {
        let delta_symbols: BTreeMap<SymbolId, SymbolVersion> = new
            .symbols
            .iter()
            .filter(|(id, sv)| {
                old.symbols.get(*id).map(|o| &o.version_hash) != Some(&sv.version_hash)
            })
            .map(|(id, sv)| (id.clone(), sv.clone()))
            .collect();
        let delta_containers: BTreeMap<ContainerId, Container> = new
            .containers
            .iter()
            .filter(|(id, c)| {
                old.containers.get(*id).map(|o| &o.container_hash) != Some(&c.container_hash)
            })
            .map(|(id, c)| (id.clone(), c.clone()))
            .collect();
        let commit = Commit::new(
            vec![parent.to_string()],
            new.snapshot_id.clone(),
            ref_name,
            store.get_commit(parent).map_or(1, |p| p.seq + 1),
            delta_symbols.keys().cloned().collect(),
        );
        store
            .commit_delta_full(DeltaCommit {
                ref_name,
                expected_parent_commit: parent,
                parent_snapshot_id: &old.snapshot_id,
                new_snapshot_id: &new.snapshot_id,
                commit: &commit,
                delta_symbols: &delta_symbols,
                delta_containers: &delta_containers,
                deleted_containers: &BTreeSet::new(),
                pins: CommitPins::NONE,
            })
            .unwrap()
    }

    #[derive(Debug, PartialEq, Eq)]
    struct Answers {
        exact: Vec<SymbolId>,
        bm25: BTreeSet<SymbolId>,
        callers: BTreeSet<SymbolId>,
        grep: Vec<SymbolId>,
        body: Option<String>,
        containers: usize,
        members: usize,
        unresolved: (usize, usize),
    }

    fn answers(store: &SqliteStore, sid: &str) -> Answers {
        let ids = |v: Vec<SymbolVersion>| v.into_iter().map(|s| s.symbol_id).collect::<Vec<_>>();
        Answers {
            exact: ids(store
                .search_symbols_in_snapshot(sid, "variant_", 100)
                .unwrap()),
            bm25: store
                .search_symbols_bm25_in_snapshot(sid, "variant", &SearchFilter::new(100))
                .unwrap()
                .into_iter()
                .map(|s| s.symbol.symbol_id)
                .collect(),
            callers: store.reverse_callers_in_snapshot(sid, TARGET).unwrap(),
            grep: ids(store.grep_in_snapshot(sid, "_marker(", 100).unwrap()),
            body: store
                .get_symbol_in_snapshot(sid, "sym_00005")
                .unwrap()
                .map(|s| s.body),
            containers: store.container_count_in_snapshot(sid).unwrap(),
            members: store
                .container_members_in_snapshot(sid, "ctr_000")
                .unwrap()
                .len(),
            unresolved: store
                .unresolved_edge_stats_in_snapshot(sid, "missing_3")
                .unwrap(),
        }
    }

    /// Answers of a fresh single-ref store whose only HEAD index was built for `snap`.
    fn oracle(snap: &Snapshot) -> Answers {
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        store.ensure_root(snap.clone(), "main").unwrap();
        answers(&store, &snap.snapshot_id)
    }

    fn count(store: &SqliteStore, sql: &str) -> i64 {
        store.conn().query_row(sql, [], |r| r.get(0)).unwrap()
    }

    fn keys_at(store: &SqliteStore, sid: &str) -> Vec<String> {
        store
            .conn()
            .prepare(
                "SELECT ref_name FROM head_refs_synced WHERE snapshot_id = ?1 ORDER BY ref_name",
            )
            .unwrap()
            .query_map(params![sid], |r| r.get(0))
            .unwrap()
            .collect::<Result<_, _>>()
            .unwrap()
    }

    fn head_of(store: &SqliteStore, ref_name: &str) -> SnapshotId {
        let cid = store.get_ref(ref_name).unwrap();
        store.get_commit(&cid).unwrap().snapshot_id
    }

    /// Overlay keys (`head_overlays.ov_key`) serving `sid`.
    fn overlays_at(store: &SqliteStore, sid: &str) -> Vec<String> {
        store
            .conn()
            .prepare("SELECT ov_key FROM head_overlays WHERE snapshot_id = ?1 ORDER BY ov_key")
            .unwrap()
            .query_map(params![sid], |r| r.get(0))
            .unwrap()
            .collect::<Result<_, _>>()
            .unwrap()
    }

    /// Exactly one index (materialized or overlay) per ref-HEAD snapshot; a materialized index
    /// elsewhere only as the base of an overlay; overlays only at ref HEADs over a materialized
    /// base; no `head_*` row or mask under an unknown key.
    fn assert_no_orphans(store: &SqliteStore, ctx: &str) {
        let heads: BTreeSet<SnapshotId> = store
            .list_refs()
            .values()
            .map(|cid| store.get_commit(cid).unwrap().snapshot_id)
            .collect();
        let conn = store.conn();
        let synced: Vec<(String, String)> = conn
            .prepare("SELECT ref_name, snapshot_id FROM head_refs_synced")
            .unwrap()
            .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
            .unwrap()
            .collect::<Result<_, _>>()
            .unwrap();
        let overlays: Vec<(String, String, String)> = conn
            .prepare("SELECT ov_key, base_key, snapshot_id FROM head_overlays")
            .unwrap()
            .query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
            .unwrap()
            .collect::<Result<_, _>>()
            .unwrap();
        let bases: BTreeSet<&String> = overlays.iter().map(|(_, b, _)| b).collect();
        for head in &heads {
            let n = synced.iter().filter(|(_, s)| s == head).count()
                + overlays.iter().filter(|(_, _, s)| s == head).count();
            assert_eq!(
                n, 1,
                "{ctx}: HEAD {head} has {n} indexes: {synced:?} {overlays:?}"
            );
        }
        for (key, sid) in &synced {
            assert!(
                heads.contains(sid) || bases.contains(key),
                "{ctx}: orphan index {key} at {sid} ({synced:?} vs heads {heads:?})"
            );
        }
        let materialized: BTreeSet<&String> = synced.iter().map(|(k, _)| k).collect();
        for (ov, base, sid) in &overlays {
            assert!(heads.contains(sid), "{ctx}: orphan overlay {ov}");
            assert!(
                materialized.contains(base),
                "{ctx}: overlay {ov} lost base {base}"
            );
        }
        let keys: BTreeSet<&String> = materialized
            .into_iter()
            .chain(overlays.iter().map(|(k, _, _)| k))
            .collect();
        for (table, col) in [
            ("head_symbols", "ref_name"),
            ("head_containers", "ref_name"),
            ("head_edges", "ref_name"),
            ("head_symbols_fts", "ref_name"),
            ("head_bodies_fts_synced", "ref_name"),
            ("head_bodies_fts_ids", "ref_name"),
            ("head_search_fts_synced", "ref_name"),
            ("head_search_fts_ids", "ref_name"),
            ("head_unresolved_edges", "ref_name"),
            ("head_overlay_masks", "ov_key"),
        ] {
            let found: Vec<String> = conn
                .prepare(&format!("SELECT DISTINCT {col} FROM {table}"))
                .unwrap()
                .query_map([], |r| r.get(0))
                .unwrap()
                .collect::<Result<_, _>>()
                .unwrap();
            assert!(
                found.iter().all(|k| keys.contains(k)),
                "{ctx}: {table} rows under unknown keys {found:?} (known {keys:?})"
            );
        }
    }

    fn temp_db(name: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("sace-shared-head-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(name);
        for suffix in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{suffix}", path.display()));
        }
        path
    }

    /// Main database file size with the WAL folded in.
    fn db_bytes(store: &SqliteStore, path: &Path) -> u64 {
        store
            .conn()
            .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")
            .unwrap();
        std::fs::metadata(path).unwrap().len()
    }

    #[test]
    fn five_forked_branches_share_one_head_index_and_read_like_an_oracle() {
        let _guard = HEAVY_TEST_LOCK
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let symbols = i64::try_from(SYMBOLS).unwrap();
        let s0 = snapshot("zero", &[]);
        let (o0, s0_id) = (oracle(&s0), s0.snapshot_id.clone());
        let path = temp_db("fork.sace.db");
        let mut store = SqliteStore::open_with_pool(&path, 0, 0).unwrap();
        let root = store.ensure_root(s0.clone(), "main").unwrap();
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_symbols"), symbols);
        let bytes_before = db_bytes(&store, &path);

        // Fork: O(1), zero `head_*` rows copied. Only the five `refs` rows change.
        let changes_before = store.conn().total_changes();
        #[expect(
            clippy::disallowed_methods,
            reason = "benchmark timing of the fork, reported only"
        )]
        let started = std::time::Instant::now();
        for b in BRANCHES {
            store.cas_ref(b, None, root.clone()).unwrap();
        }
        let fork_elapsed = started.elapsed();
        assert_eq!(
            store.conn().total_changes() - changes_before,
            BRANCHES.len() as u64,
            "forking must write only the refs rows"
        );
        eprintln!(
            "#74 fork of {} branches over {SYMBOLS} symbols: {fork_elapsed:?}",
            BRANCHES.len()
        );
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_symbols"), symbols);
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_refs_synced"), 1);
        let growth = db_bytes(&store, &path).saturating_sub(bytes_before);
        assert!(
            growth < 100_000,
            "5 forks grew the database by {growth} bytes"
        );
        for r in std::iter::once("main").chain(BRANCHES) {
            assert_eq!(head_of(&store, r), s0_id);
            assert_eq!(answers(&store, &s0_id), o0, "ref {r}");
        }
        assert_no_orphans(&store, "fork");

        // b4 diverges first while main stays: b4 gets an O(k) overlay over main's untouched
        // index (#77), never a full copy.
        let sb = snapshot("beta", &[3, 77, 1_500]);
        let ob = oracle(&sb);
        let b4_head = commit_on(&mut store, "b4", &root, &s0, &sb);
        assert_eq!(keys_at(&store, &s0_id), ["main"]);
        assert!(keys_at(&store, &sb.snapshot_id).is_empty());
        assert_eq!(overlays_at(&store, &sb.snapshot_id), ["b4"]);
        assert_eq!(
            count(&store, "SELECT COUNT(*) FROM head_symbols"),
            symbols + 3
        );
        assert_eq!(answers(&store, &s0_id), o0);
        assert_eq!(answers(&store, &sb.snapshot_id), ob);
        assert_no_orphans(&store, "b4 diverged");

        // main advances in O(k) in place: b4's overlay adopts the 2 pre-images, and b0..b3
        // (left at s0) share one new overlay holding exactly those 2 pre-images.
        let sm = snapshot("alpha", &[5, 900]);
        let om = oracle(&sm);
        let main_head = commit_on(&mut store, "main", &root, &s0, &sm);
        assert_eq!(keys_at(&store, &sm.snapshot_id), ["main"]);
        assert!(keys_at(&store, &s0_id).is_empty());
        assert_eq!(overlays_at(&store, &s0_id), ["b0"]);
        assert_eq!(
            count(&store, "SELECT COUNT(*) FROM head_symbols"),
            symbols + 3 + 2 + 2
        );
        assert_eq!(answers(&store, &s0_id), o0, "stranded branches");
        assert_eq!(answers(&store, &sm.snapshot_id), om);
        assert_eq!(answers(&store, &sb.snapshot_id), ob);
        assert_no_orphans(&store, "main advanced");

        // A branch left at s0 commits: the shared s0 overlay is copied (O(overlay)), never main.
        // `sc` keeps s0's symbols 5 / 900, so b3's overlay holds them plus its own edit.
        let sc = snapshot("gamma", &[11]);
        let oc = oracle(&sc);
        commit_on(&mut store, "b3", &root, &s0, &sc);
        assert!(keys_at(&store, &sc.snapshot_id).is_empty());
        assert_eq!(overlays_at(&store, &sc.snapshot_id), ["b3"]);
        assert_eq!(answers(&store, &sc.snapshot_id), oc);
        assert_eq!(answers(&store, &s0_id), o0, "b0..b2 still at s0");
        assert_no_orphans(&store, "b3 diverged");

        // Deleting 4 branches leaves main and b4 intact and purges the s0 / b3 overlays.
        for b in &BRANCHES[..4] {
            store.delete_ref(b).unwrap();
            assert_no_orphans(&store, b);
        }
        assert_eq!(
            count(&store, "SELECT COUNT(*) FROM head_symbols"),
            symbols + 5
        );
        assert_eq!(answers(&store, &sm.snapshot_id), om);
        assert_eq!(answers(&store, &sb.snapshot_id), ob);

        // The owner of a shared index is deleted while a sharer remains: the index survives.
        store.cas_ref("e", None, b4_head).unwrap();
        store.delete_ref("b4").unwrap();
        assert_eq!(overlays_at(&store, &sb.snapshot_id), ["b4"]);
        assert_eq!(answers(&store, &sb.snapshot_id), ob);
        // Re-creating `b4` elsewhere must not clobber the live key `b4` (serving `e`).
        store.cas_ref("b4", None, root.clone()).unwrap();
        assert_eq!(keys_at(&store, &s0_id), ["b4#1"]);
        assert_eq!(answers(&store, &sb.snapshot_id), ob);
        assert_eq!(answers(&store, &s0_id), o0);
        assert_no_orphans(&store, "b4 re-created");
        store.delete_ref("b4").unwrap();
        store.delete_ref("e").unwrap();
        assert_no_orphans(&store, "sharers deleted");
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_symbols"), symbols);
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_refs_synced"), 1);

        // gc_sweep and a reopen keep main's single index exact.
        store.gc_sweep();
        assert_no_orphans(&store, "gc_sweep");
        assert_eq!(answers(&store, &sm.snapshot_id), om);
        drop(store);
        let store = SqliteStore::open_with_pool(&path, 0, 2).unwrap();
        assert_eq!(store.get_ref("main").unwrap(), main_head);
        assert_eq!(answers(&store, &sm.snapshot_id), om);
        assert_no_orphans(&store, "reopened");
    }

    /// Databases written before #74 hold one full index copy per ref: they keep working, a
    /// commit hands each ref its own copy, and `gc_sweep` / `delete_ref` drop the duplicates.
    #[test]
    fn legacy_per_ref_index_copies_migrate_to_one_shared_index() {
        let s0 = snapshot("zero", &[]);
        let sm = snapshot("alpha", &[5]);
        let (o0, om) = (oracle(&s0), oracle(&sm));
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        let root = store.ensure_root(s0.clone(), "main").unwrap();
        let legacy_copy = |store: &SqliteStore, key: &str| {
            let mut conn = store.conn();
            let tx = conn.transaction().unwrap();
            SqliteStore::rebuild_head_index_in_tx(&tx, key, &s0.snapshot_id).unwrap();
            tx.commit().unwrap();
        };
        for b in ["b0", "b1"] {
            store.cas_ref(b, None, root.clone()).unwrap();
            legacy_copy(&store, b);
        }
        assert_eq!(keys_at(&store, &s0.snapshot_id), ["b0", "b1", "main"]);
        assert_eq!(answers(&store, &s0.snapshot_id), o0);

        // main moves: it advances its own copy, the branches keep theirs (no strand, no rebuild).
        commit_on(&mut store, "main", &root, &s0, &sm);
        assert_eq!(keys_at(&store, &sm.snapshot_id), ["main"]);
        assert_eq!(keys_at(&store, &s0.snapshot_id), ["b0"], "one copy kept");
        assert_eq!(answers(&store, &s0.snapshot_id), o0);
        assert_eq!(answers(&store, &sm.snapshot_id), om);
        assert_no_orphans(&store, "main moved");

        // gc_sweep dedups a re-introduced copy and keeps reclaim accounting unchanged.
        legacy_copy(&store, "b1");
        assert_eq!(store.gc_sweep(), 0);
        assert_eq!(keys_at(&store, &s0.snapshot_id), ["b0"]);
        assert_no_orphans(&store, "gc_sweep");

        // delete_ref of the copy's namesake keeps the index while b1 still sits there.
        store.delete_ref("b0").unwrap();
        assert_eq!(keys_at(&store, &s0.snapshot_id), ["b0"]);
        assert_eq!(answers(&store, &s0.snapshot_id), o0);
        store.delete_ref("b1").unwrap();
        assert!(keys_at(&store, &s0.snapshot_id).is_empty());
        assert_no_orphans(&store, "deleted");
        assert_eq!(answers(&store, &sm.snapshot_id), om);
    }

    /// `gc_sweep` must still compact the delta HEAD of a ref left behind without an index, or it
    /// pins that ref's whole delta chain (pre-#74 every HEAD was indexed and compacted).
    #[test]
    fn gc_sweep_compacts_the_delta_head_of_a_stranded_ref() {
        let (s0, s1, s2) = (
            snapshot("zero", &[]),
            snapshot("one", &[7]),
            snapshot("two", &[7, 8]),
        );
        let o1 = oracle(&s1);
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        let root = store.ensure_root(s0.clone(), "main").unwrap();
        let c1 = commit_on(&mut store, "main", &root, &s0, &s1);
        store.cas_ref("feature", None, c1.clone()).unwrap();
        commit_on(&mut store, "main", &c1, &s1, &s2);
        assert!(
            keys_at(&store, &s1.snapshot_id).is_empty(),
            "feature is stranded"
        );

        assert_eq!(store.gc_sweep(), 1, "the root snapshot is reclaimable");
        assert!(!store.has_snapshot(&s0.snapshot_id));
        assert_eq!(answers(&store, &s1.snapshot_id), o1);
        assert_eq!(head_of(&store, "feature"), s1.snapshot_id);
        assert_no_orphans(&store, "gc");
    }
}

#[cfg(test)]
mod overlay_head_index_tests {
    //! O(k) overlay HEAD indexes for diverged refs (issue #77): a branch's first divergent commit
    //! writes only its delta (no full `head_*` copy), `main` keeps advancing in place while every
    //! overlay adopts the pre-images it needs, and every read on every ref equals an independent
    //! single-ref oracle store built from the same snapshot.

    use super::*;
    use sace_model::{Contract, DependencyEdge};

    const TARGET: &str = "sym_00000";

    /// Mutable repository model: `snapshot` derives container members and hashes from it.
    #[derive(Clone)]
    struct Model {
        syms: BTreeMap<SymbolId, SymbolVersion>,
        ctrs: BTreeMap<ContainerId, Container>,
    }

    fn sym(id: &str, name: &str, ctr: &str, calls: bool, body: String, rank: u64) -> SymbolVersion {
        let refs = if calls {
            BTreeSet::from([DependencyEdge {
                to: TARGET.into(),
                kind: EdgeKind::Calls,
            }])
        } else {
            BTreeSet::from([DependencyEdge {
                to: format!("missing_{}", rank % 7),
                kind: EdgeKind::Unresolved,
            }])
        };
        let mut sv = SymbolVersion {
            symbol_id: id.into(),
            alive: true,
            language: "rust".into(),
            kind: if rank.is_multiple_of(5) {
                "struct"
            } else {
                "function"
            }
            .into(),
            display_name: name.into(),
            namespace: "value".into(),
            container_id: ctr.into(),
            parent_id: None,
            visibility: "pub".into(),
            body,
            doc: String::new(),
            contract: Contract::new("rust", format!("fn {name}();")),
            refs,
            order_rank: rank,
            body_hash: String::new(),
            version_hash: String::new(),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        };
        sv.rehash();
        sv
    }

    fn ctr_id(c: usize) -> String {
        format!("ctr_{c:03}")
    }

    /// `n` symbols in containers of `per` (a third call `TARGET`, the rest one unresolved name).
    fn model(n: usize, per: usize) -> Model {
        let mut m = Model {
            syms: BTreeMap::new(),
            ctrs: BTreeMap::new(),
        };
        for i in 0..n {
            let cid = ctr_id(i / per);
            m.ctrs.entry(cid.clone()).or_insert_with(|| {
                Container::new(
                    cid.clone(),
                    "rust",
                    "module",
                    format!("src/{cid}.rs"),
                    false,
                )
            });
            let calls = i > 0 && i % 3 == 0;
            let name = format!("helper_fn_{i}");
            let body = if calls {
                format!("fn {name}() {{ helper_fn_0(); }}")
            } else {
                format!("fn {name}() {{}}")
            };
            let id = format!("sym_{i:05}");
            m.syms
                .insert(id.clone(), sym(&id, &name, &cid, calls, body, i as u64));
        }
        m
    }

    impl Model {
        fn snapshot(&self) -> Snapshot {
            let mut ctrs = self.ctrs.clone();
            for c in ctrs.values_mut() {
                c.members.clear();
            }
            for sv in self.syms.values().filter(|s| s.alive) {
                if let Some(c) = ctrs.get_mut(&sv.container_id) {
                    c.members.push(sv.symbol_id.clone());
                }
            }
            for c in ctrs.values_mut() {
                c.rehash();
            }
            Snapshot::from_maps(self.syms.clone(), ctrs)
        }

        /// Rename `id` to `variant_{tag}_{id}`, drop its call and give it a marker body.
        fn edit(&mut self, id: &str, tag: &str) {
            let sv = self.syms.get_mut(id).unwrap();
            let name = format!("variant_{tag}_{id}");
            sv.body = format!("fn {name}() {{ variant_{tag}_marker(); }}");
            sv.display_name.clone_from(&name);
            sv.contract = Contract::new("rust", format!("fn {name}();"));
            sv.refs = BTreeSet::from([DependencyEdge {
                to: format!("missing_{tag}"),
                kind: EdgeKind::Unresolved,
            }]);
            sv.rehash();
        }

        fn create(&mut self, id: &str, ctr: &str, tag: &str) {
            let name = format!("n_{tag}_{id}");
            let body = format!("fn {name}() {{ variant_{tag}_marker(); helper_fn_0(); }}");
            self.syms
                .insert(id.into(), sym(id, &name, ctr, true, body, 9_999));
        }

        fn kill(&mut self, id: &str) {
            let sv = self.syms.get_mut(id).unwrap();
            sv.alive = false;
            sv.rehash();
        }

        fn move_to(&mut self, id: &str, ctr: &str) {
            let sv = self.syms.get_mut(id).unwrap();
            sv.container_id = ctr.into();
            sv.rehash();
        }

        fn rename_ctr(&mut self, cid: &str, path: &str) {
            let c = self.ctrs.get_mut(cid).unwrap();
            c.path_meta = path.into();
            c.rehash();
        }

        /// Delete container `cid`, killing its live members (as `delete_container` requires).
        fn delete_ctr(&mut self, cid: &str) {
            self.ctrs.remove(cid);
            let ids: Vec<String> = self
                .syms
                .values()
                .filter(|s| s.alive && s.container_id == cid)
                .map(|s| s.symbol_id.clone())
                .collect();
            for id in ids {
                self.kill(&id);
            }
        }
    }

    /// Commit `new` on `ref_name` (HEAD `parent`, at `old`) via the production O(k) delta path.
    fn commit_on(
        store: &mut SqliteStore,
        ref_name: &str,
        parent: &str,
        old: &Snapshot,
        new: &Snapshot,
    ) -> CommitId {
        let delta_symbols: BTreeMap<SymbolId, SymbolVersion> = new
            .symbols
            .iter()
            .filter(|(id, sv)| {
                old.symbols.get(*id).map(|o| &o.version_hash) != Some(&sv.version_hash)
            })
            .map(|(id, sv)| (id.clone(), sv.clone()))
            .collect();
        let delta_containers: BTreeMap<ContainerId, Container> = new
            .containers
            .iter()
            .filter(|(id, c)| {
                old.containers.get(*id).map(|o| &o.container_hash) != Some(&c.container_hash)
            })
            .map(|(id, c)| (id.clone(), c.clone()))
            .collect();
        let deleted_containers: BTreeSet<ContainerId> = old
            .containers
            .keys()
            .filter(|id| !new.containers.contains_key(*id))
            .cloned()
            .collect();
        let commit = Commit::new(
            vec![parent.to_string()],
            new.snapshot_id.clone(),
            ref_name,
            store.get_commit(parent).map_or(1, |p| p.seq + 1),
            delta_symbols.keys().cloned().collect(),
        );
        store
            .commit_delta_full(DeltaCommit {
                ref_name,
                expected_parent_commit: parent,
                parent_snapshot_id: &old.snapshot_id,
                new_snapshot_id: &new.snapshot_id,
                commit: &commit,
                delta_symbols: &delta_symbols,
                delta_containers: &delta_containers,
                deleted_containers: &deleted_containers,
                pins: CommitPins::NONE,
            })
            .unwrap()
    }

    /// Every `ObjectStore` read the HEAD indexes serve, on one snapshot.
    #[derive(Debug, PartialEq)]
    struct Reads {
        symbols: Vec<Option<(String, bool, String)>>,
        exact: Vec<SymbolId>,
        exact_short: Vec<SymbolId>,
        exact_filtered: Vec<SymbolId>,
        bm25: BTreeSet<SymbolId>,
        bm25_prefix: BTreeSet<SymbolId>,
        callers: BTreeSet<SymbolId>,
        grep: Vec<SymbolId>,
        grep_short: Vec<SymbolId>,
        containers: Vec<ContainerId>,
        prefixed: Vec<ContainerId>,
        paths: BTreeSet<String>,
        count: usize,
        members: Vec<Vec<SymbolId>>,
        by_path: Vec<Option<ContainerId>>,
        collisions: Vec<(bool, bool)>,
        unresolved: (usize, usize),
        closure: (Vec<SymbolId>, Vec<ContainerId>),
    }

    fn reads(store: &SqliteStore, sid: &str, probes: &Model) -> Reads {
        let ids = |v: Vec<SymbolVersion>| v.into_iter().map(|s| s.symbol_id).collect::<Vec<_>>();
        let probe_ids = [
            "sym_00000",
            "sym_00005",
            "sym_00011",
            "sym_00042",
            "new_0",
            "new_1",
            "nope",
        ];
        let probe_ctrs: Vec<String> = (0..4).map(ctr_id).chain(["ctr_new".into()]).collect();
        let prefix = SearchFilter {
            path_prefix: Some("src/ctr_00".into()),
            kind: None,
            limit: 1_000,
        };
        let closure = store
            .get_closure_snapshot(sid, &BTreeSet::from([ctr_id(1)]))
            .unwrap();
        Reads {
            symbols: probe_ids
                .iter()
                .map(|id| {
                    store
                        .get_symbol_in_snapshot(sid, id)
                        .unwrap()
                        .map(|s| (s.version_hash, s.alive, s.container_id))
                })
                .collect(),
            exact: ids(store
                .search_symbols_in_snapshot(sid, "variant_", 1_000)
                .unwrap()),
            exact_short: ids(store.search_symbols_in_snapshot(sid, "n_", 1_000).unwrap()),
            exact_filtered: ids(store
                .search_symbols_filtered_in_snapshot(sid, "fn_1", &prefix)
                .unwrap()),
            bm25: store
                .search_symbols_bm25_in_snapshot(sid, "variant marker", &SearchFilter::new(1_000))
                .unwrap()
                .into_iter()
                .map(|s| s.symbol.symbol_id)
                .collect(),
            bm25_prefix: store
                .search_symbols_bm25_in_snapshot(sid, "helper", &prefix)
                .unwrap()
                .into_iter()
                .map(|s| s.symbol.symbol_id)
                .collect(),
            callers: store.reverse_callers_in_snapshot(sid, TARGET).unwrap(),
            grep: ids(store.grep_in_snapshot(sid, "_marker(", 1_000).unwrap()),
            grep_short: ids(store.grep_in_snapshot(sid, "{}", 1_000).unwrap()),
            containers: store
                .list_containers_in_snapshot(sid, "")
                .unwrap()
                .into_iter()
                .map(|c| c.container_id)
                .collect(),
            prefixed: store
                .list_containers_in_snapshot(sid, "src/ctr_00")
                .unwrap()
                .into_iter()
                .map(|c| c.container_id)
                .collect(),
            paths: store.container_paths_in_snapshot(sid).unwrap(),
            count: store.container_count_in_snapshot(sid).unwrap(),
            members: probe_ctrs
                .iter()
                .map(|c| ids(store.container_members_in_snapshot(sid, c).unwrap()))
                .collect(),
            by_path: [
                "src/ctr_000.rs",
                "src/ctr_002.rs",
                "src/moved.rs",
                "src/ctr_new.rs",
            ]
            .iter()
            .map(|p| store.find_container_by_path_in_snapshot(sid, p).unwrap())
            .collect(),
            collisions: probes
                .syms
                .values()
                .filter(|s| probe_ids.contains(&s.symbol_id.as_str()))
                .map(|s| {
                    let key = s.scope_key();
                    let own = BTreeSet::from([s.symbol_id.clone()]);
                    (
                        store
                            .find_scope_collision_in_snapshot(sid, &key, &BTreeSet::new())
                            .unwrap()
                            .is_some(),
                        store
                            .find_scope_collision_in_snapshot(sid, &key, &own)
                            .unwrap()
                            .is_some(),
                    )
                })
                .collect(),
            unresolved: store
                .unresolved_edge_stats_in_snapshot(sid, "missing_3")
                .unwrap(),
            closure: (
                closure.symbols.into_keys().collect(),
                closure.containers.into_keys().collect(),
            ),
        }
    }

    /// The reads of a fresh single-ref store whose only HEAD index was built for `snap`.
    fn oracle(snap: &Snapshot, probes: &Model) -> Reads {
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        store.ensure_root(snap.clone(), "main").unwrap();
        reads(&store, &snap.snapshot_id, probes)
    }

    fn count(store: &SqliteStore, sql: &str) -> i64 {
        store.conn().query_row(sql, [], |r| r.get(0)).unwrap()
    }

    #[test]
    fn historical_prefix_queries_recheck_changed_rows_without_decoding_unrelated_bodies() {
        let mut model = model(512, 1);
        model.edit("sym_00010", "needle");
        model.edit("sym_00200", "needle");
        model.rename_ctr(&ctr_id(200), "docs/target.rs");
        let before = model.snapshot();
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        let base = store.ensure_root(before.clone(), "main").unwrap();
        model.kill("sym_00200");
        model.rename_ctr(&ctr_id(200), "src/target.rs");
        let after = model.snapshot();
        commit_on(&mut store, "main", &base, &before, &after);

        // A full historical snapshot load or body scan would decode this earlier blob.
        store
            .conn()
            .execute(
                "UPDATE symbol_blobs SET payload = 'invalid' WHERE version_hash = ?1",
                params![before.symbols["sym_00000"].version_hash],
            )
            .unwrap();
        assert!(store.get_snapshot(&before.snapshot_id).is_err());
        let grep = store
            .grep_filtered_in_snapshot(&before.snapshot_id, "needle_marker", "docs/", 1)
            .unwrap();
        assert_eq!(grep[0].symbol_id, "sym_00200");
        let filter = SearchFilter {
            path_prefix: Some("docs/".into()),
            ..SearchFilter::new(1)
        };
        let names = store
            .search_symbols_filtered_in_snapshot(&before.snapshot_id, "variant_needle", &filter)
            .unwrap();
        assert_eq!(names[0].symbol_id, "sym_00200");
        assert_eq!(
            store
                .find_container_by_path_prefix(&before.snapshot_id, "docs/")
                .unwrap(),
            Some(ctr_id(200))
        );
        assert!(
            store
                .list_containers_in_snapshot(&after.snapshot_id, "docs/")
                .unwrap()
                .is_empty()
        );
        assert!(
            store
                .grep_filtered_in_snapshot(&after.snapshot_id, "needle_marker", "docs/", 1)
                .unwrap()
                .is_empty()
        );
    }

    fn materialized_at(store: &SqliteStore, sid: &str) -> Vec<String> {
        store
            .conn()
            .prepare(
                "SELECT ref_name FROM head_refs_synced WHERE snapshot_id = ?1 ORDER BY ref_name",
            )
            .unwrap()
            .query_map(params![sid], |r| r.get(0))
            .unwrap()
            .collect::<Result<_, _>>()
            .unwrap()
    }

    fn overlays_at(store: &SqliteStore, sid: &str) -> Vec<String> {
        store
            .conn()
            .prepare("SELECT ov_key FROM head_overlays WHERE snapshot_id = ?1 ORDER BY ov_key")
            .unwrap()
            .query_map(params![sid], |r| r.get(0))
            .unwrap()
            .collect::<Result<_, _>>()
            .unwrap()
    }

    /// Exactly one index per ref HEAD; materialized elsewhere only as an overlay base; overlays
    /// over a materialized base; no row or mask under an unknown key.
    fn assert_bookkeeping(store: &SqliteStore, ctx: &str) {
        let heads: BTreeSet<SnapshotId> = store
            .list_refs()
            .values()
            .map(|cid| store.get_commit(cid).unwrap().snapshot_id)
            .collect();
        let conn = store.conn();
        let pairs = |sql: &str| -> Vec<(String, String)> {
            conn.prepare(sql)
                .unwrap()
                .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
                .unwrap()
                .collect::<Result<_, _>>()
                .unwrap()
        };
        let synced = pairs("SELECT ref_name, snapshot_id FROM head_refs_synced");
        let overlays = pairs("SELECT ov_key, snapshot_id FROM head_overlays");
        let bases: BTreeSet<String> = pairs("SELECT base_key, ov_key FROM head_overlays")
            .into_iter()
            .map(|(b, _)| b)
            .collect();
        for head in &heads {
            let n = synced
                .iter()
                .chain(&overlays)
                .filter(|(_, s)| s == head)
                .count();
            assert_eq!(n, 1, "{ctx}: HEAD {head}: {synced:?} {overlays:?}");
        }
        for (key, sid) in &synced {
            assert!(
                heads.contains(sid) || bases.contains(key),
                "{ctx}: orphan {key}"
            );
        }
        let keys: BTreeSet<&String> = synced.iter().chain(&overlays).map(|(k, _)| k).collect();
        assert!(
            bases.iter().all(|b| synced.iter().any(|(k, _)| k == b)),
            "{ctx}: lost base"
        );
        for (table, col) in [
            ("head_symbols", "ref_name"),
            ("head_containers", "ref_name"),
            ("head_edges", "ref_name"),
            ("head_symbols_fts", "ref_name"),
            ("head_bodies_fts_ids", "ref_name"),
            ("head_search_fts_ids", "ref_name"),
            ("head_unresolved_edges", "ref_name"),
            ("head_overlay_masks", "ov_key"),
        ] {
            let found: Vec<String> = conn
                .prepare(&format!("SELECT DISTINCT {col} FROM {table}"))
                .unwrap()
                .query_map([], |r| r.get(0))
                .unwrap()
                .collect::<Result<_, _>>()
                .unwrap();
            assert!(
                found.iter().all(|k| keys.contains(k)),
                "{ctx}: {table} leaked {found:?} (known {keys:?})"
            );
        }
    }

    /// Every ref's reads equal its oracle's; with `snapshots`, `get_snapshot` (delta chains, not
    /// HEAD indexes, but rewritten by `gc_sweep` compaction) returns its exact content too.
    fn assert_parity(
        store: &SqliteStore,
        heads: &BTreeMap<String, (CommitId, Model)>,
        oracles: &mut BTreeMap<SnapshotId, Reads>,
        snapshots: bool,
        ctx: &str,
    ) {
        for (r, (cid, m)) in heads {
            let snap = m.snapshot();
            assert_eq!(store.get_ref(r).unwrap(), *cid, "{ctx}: {r}");
            assert_eq!(store.get_commit(cid).unwrap().snapshot_id, snap.snapshot_id);
            if snapshots {
                let got = store.get_snapshot(&snap.snapshot_id).unwrap();
                assert_eq!(got.symbols, snap.symbols, "{ctx}: {r} get_snapshot symbols");
                assert_eq!(
                    got.containers, snap.containers,
                    "{ctx}: {r} get_snapshot containers"
                );
            }
            let want = oracles
                .entry(snap.snapshot_id.clone())
                .or_insert_with(|| oracle(&snap, m));
            assert_eq!(reads(store, &snap.snapshot_id, m), *want, "{ctx}: ref {r}");
        }
        assert_bookkeeping(store, ctx);
    }

    fn temp_db(name: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("sace-overlay-head-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(name);
        for suffix in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{suffix}", path.display()));
        }
        path
    }

    /// Main database file size with the WAL folded in.
    fn db_bytes(store: &SqliteStore, path: &Path) -> u64 {
        store
            .conn()
            .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")
            .unwrap();
        std::fs::metadata(path).unwrap().len()
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "benchmark timing of commits, reported only (assertions use row counts)"
    )]
    fn timed<T>(f: impl FnOnce() -> T) -> (T, std::time::Duration) {
        let started = std::time::Instant::now();
        let out = f();
        (out, started.elapsed())
    }

    /// Scale gate: 5,000 symbols, 10 forked branches with 1-3 edits each, then `main` advances
    /// twice (content edits, a created / killed / moved symbol, a container path rename) while
    /// all 10 overlays depend on it. Every first divergent commit writes O(k) rows (a full copy
    /// would write >= 5,000), the 10 overlays grow the file by a small fraction of one index, and
    /// every ref reads exactly like its oracle, also after `gc_sweep` and a reopen. Finally one
    /// branch outgrows 1/4 of its base and is materialized.
    #[test]
    fn ten_diverged_branches_overlay_main_in_o_k_and_read_like_oracles() {
        const N: usize = 5_000;
        let _guard = HEAVY_TEST_LOCK
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let path = temp_db("scale.sace.db");
        let mut store = SqliteStore::open_with_pool(&path, 0, 0).unwrap();
        let m0 = model(N, 100);
        let s0 = m0.snapshot();
        let root = store.ensure_root(s0.clone(), "main").unwrap();
        let n = i64::try_from(N).unwrap();
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_symbols"), n);
        let bytes_root = db_bytes(&store, &path);

        let mut heads: BTreeMap<String, (CommitId, Model)> = BTreeMap::new();
        heads.insert("main".into(), (root.clone(), m0.clone()));
        let branches: Vec<String> = (0..10).map(|i| format!("b{i}")).collect();
        for b in &branches {
            store.cas_ref(b, None, root.clone()).unwrap();
        }
        let mut edits = 0i64;
        for (i, b) in branches.iter().enumerate() {
            let mut m = m0.clone();
            let k = 1 + i % 3;
            for j in 0..k {
                m.edit(&format!("sym_{:05}", 7 + 300 * i + 11 * j), b);
            }
            edits += i64::try_from(k).unwrap();
            let s = m.snapshot();
            let before = store.conn().total_changes();
            let (cid, took) = timed(|| commit_on(&mut store, b, &root, &s0, &s));
            let changes = store.conn().total_changes() - before;
            eprintln!(
                "#77 first divergent commit of {b} ({k} edits, {N} symbols): {took:?}, {changes} row changes"
            );
            // A full per-branch copy writes > 25k rows here; FTS5 segment merges add noise.
            assert!(changes < 2_000, "{b}: {changes} row changes is not O(k)");
            assert_eq!(overlays_at(&store, &s.snapshot_id), [b.as_str()]);
            heads.insert(b.clone(), (cid, m));
        }
        assert_eq!(materialized_at(&store, &s0.snapshot_id), ["main"]);
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_refs_synced"), 1);
        assert_eq!(
            count(&store, "SELECT COUNT(*) FROM head_symbols"),
            n + edits
        );
        let growth = db_bytes(&store, &path).saturating_sub(bytes_root);
        eprintln!(
            "#77 10 diverged branches grew the database by {growth} bytes (root: {bytes_root} bytes)"
        );
        assert!(
            growth * 10 < bytes_root,
            "10 overlays grew the database by {growth} bytes"
        );
        let mut oracles = BTreeMap::new();
        assert_parity(&store, &heads, &mut oracles, false, "diverged");

        // main advances twice in place; each overlay adopts the pre-images it needs.
        let mut mm = m0.clone();
        for id in ["sym_00007", "sym_00042", "sym_00611"] {
            mm.edit(id, "main1");
        }
        mm.create("new_0", &ctr_id(0), "main1");
        mm.kill("sym_00005");
        mm.move_to("sym_00011", &ctr_id(3));
        let s1 = mm.snapshot();
        let before = store.conn().total_changes();
        let (c1, took) = timed(|| commit_on(&mut store, "main", &root, &s0, &s1));
        let changes = store.conn().total_changes() - before;
        eprintln!("#77 main commit over 10 overlays: {took:?}, {changes} row changes");
        assert!(changes < 4_000, "main advance: {changes} row changes");
        heads.insert("main".into(), (c1.clone(), mm.clone()));
        assert_eq!(materialized_at(&store, &s1.snapshot_id), ["main"]);
        assert_parity(&store, &heads, &mut oracles, false, "main advanced");

        let s1_snap = s1;
        mm.rename_ctr(&ctr_id(2), "src/moved.rs");
        mm.create("new_1", &ctr_id(2), "main2");
        let s2 = mm.snapshot();
        let (c2, took) = timed(|| commit_on(&mut store, "main", &c1, &s1_snap, &s2));
        eprintln!("#77 main container rename over 10 overlays: {took:?}");
        heads.insert("main".into(), (c2, mm.clone()));
        assert_parity(
            &store,
            &heads,
            &mut oracles,
            false,
            "main renamed a container",
        );
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_refs_synced"), 1);

        // A diverged branch keeps committing on its overlay (no copy, no rebuild).
        let (b0_cid, mut b0) = heads["b0"].clone();
        let b0_old = b0.snapshot();
        b0.delete_ctr(&ctr_id(4));
        b0.create("new_1", &ctr_id(1), "b0b");
        let b0_new = b0.snapshot();
        let cid = commit_on(&mut store, "b0", &b0_cid, &b0_old, &b0_new);
        assert_eq!(overlays_at(&store, &b0_new.snapshot_id), ["b0"]);
        heads.insert("b0".into(), (cid, b0));
        assert_parity(&store, &heads, &mut oracles, false, "b0 second commit");

        store.gc_sweep();
        assert_parity(&store, &heads, &mut oracles, true, "gc_sweep");
        drop(store);
        let mut store = SqliteStore::open_with_pool(&path, 0, 2).unwrap();
        assert_parity(&store, &heads, &mut oracles, false, "reopened");

        // b1 rewrites > 1/4 of the repository: its overlay is materialized.
        let (b1_cid, mut b1) = heads["b1"].clone();
        let b1_old = b1.snapshot();
        for i in (0..N).step_by(2).take(2_100) {
            let id = format!("sym_{i:05}");
            if b1.syms[&id].alive {
                b1.edit(&id, "big");
            }
        }
        let b1_new = b1.snapshot();
        let cid = commit_on(&mut store, "b1", &b1_cid, &b1_old, &b1_new);
        assert!(overlays_at(&store, &b1_new.snapshot_id).is_empty());
        assert_eq!(materialized_at(&store, &b1_new.snapshot_id), ["b1"]);
        heads.insert("b1".into(), (cid, b1));
        assert_parity(&store, &heads, &mut oracles, false, "b1 materialized");

        for b in &branches {
            store.delete_ref(b).unwrap();
            heads.remove(b);
            assert_bookkeeping(&store, b);
        }
        assert_parity(&store, &heads, &mut oracles, true, "branches deleted");
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_overlays"), 0);
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_overlay_masks"), 0);
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_symbols"), n + 2);
        drop(store);
        for suffix in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{suffix}", path.display()));
        }
    }

    /// Databases written before #77: no overlay tables (created on open) and refs left at an old
    /// snapshot with no index at all (#74 "stranded" refs). They read through the historical
    /// path, their next commit materializes them once, and `gc_sweep` / reopen stay exact.
    #[test]
    fn legacy_databases_with_stranded_refs_migrate_cleanly() {
        let path = temp_db("legacy.sace.db");
        let m0 = model(200, 20);
        let s0 = m0.snapshot();
        let mut heads: BTreeMap<String, (CommitId, Model)> = BTreeMap::new();
        let mut oracles = BTreeMap::new();
        {
            let mut store = SqliteStore::open_with_pool(&path, 0, 0).unwrap();
            let root = store.ensure_root(s0.clone(), "main").unwrap();
            store.cas_ref("b1", None, root.clone()).unwrap();
            let mut m1 = m0.clone();
            m1.edit("sym_00011", "main");
            let s1 = m1.snapshot();
            let c1 = commit_on(&mut store, "main", &root, &s0, &s1);
            heads.insert("main".into(), (c1, m1));
            heads.insert("b1".into(), (root, m0.clone()));
            // Strand b1 as #74 left it (no index), then drop the #77 tables entirely.
            let ov = overlays_at(&store, &s0.snapshot_id);
            assert_eq!(ov, ["b1"]);
            let mut conn = store.conn();
            let tx = conn.transaction().unwrap();
            SqliteStore::drop_head_index_in_tx(&tx, &ov[0]).unwrap();
            tx.commit().unwrap();
            conn.execute_batch("DROP TABLE head_overlay_masks; DROP TABLE head_overlays;")
                .unwrap();
        }
        let mut store = SqliteStore::open_with_pool(&path, 0, 2).unwrap();
        assert_eq!(count(&store, "SELECT COUNT(*) FROM head_overlays"), 0);
        // b1 is stranded: exact through the historical path, then its next commit materializes it.
        for (r, (_, m)) in &heads {
            let snap = m.snapshot();
            let want = oracles
                .entry(snap.snapshot_id.clone())
                .or_insert_with(|| oracle(&snap, m));
            assert_eq!(reads(&store, &snap.snapshot_id, m), *want, "stranded {r}");
        }
        let (b1_cid, mut b1) = heads["b1"].clone();
        let old = b1.snapshot();
        b1.edit("sym_00003", "b1");
        let new = b1.snapshot();
        let cid = commit_on(&mut store, "b1", &b1_cid, &old, &new);
        assert_eq!(materialized_at(&store, &new.snapshot_id), ["b1"]);
        heads.insert("b1".into(), (cid, b1.clone()));
        assert_parity(&store, &heads, &mut oracles, true, "stranded ref committed");
        // From here on b1 diverges like any branch: main's next commit gives it no overlay
        // (it owns a materialized index), a new fork of main does.
        store.cas_ref("b2", None, heads["main"].0.clone()).unwrap();
        heads.insert("b2".into(), heads["main"].clone());
        let (b2_cid, mut b2) = heads["b2"].clone();
        let old = b2.snapshot();
        b2.create("new_0", &ctr_id(2), "b2");
        let new = b2.snapshot();
        let cid = commit_on(&mut store, "b2", &b2_cid, &old, &new);
        assert_eq!(overlays_at(&store, &new.snapshot_id), ["b2"]);
        heads.insert("b2".into(), (cid, b2));
        store.gc_sweep();
        assert_parity(&store, &heads, &mut oracles, true, "gc_sweep");
        drop(store);
        let store = SqliteStore::open_with_pool(&path, 0, 2).unwrap();
        assert_parity(&store, &heads, &mut oracles, true, "reopened");
        drop(store);
        for suffix in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{suffix}", path.display()));
        }
    }

    /// Issue #278: the scope key includes `parent_id`, so the store's collision lookup (indexed
    /// on `(container, namespace, name)`) must not report a same-named member of ANOTHER parent
    /// (`new` in two `impl` blocks of `axum/src/util.rs`), on a materialized HEAD index, on a
    /// diverged branch's overlay and on a historical (non-indexed) snapshot alike, while a
    /// same-named member of the SAME parent still collides.
    #[test]
    fn scope_collision_lookup_is_parent_aware_on_every_read_path() {
        const CTR: &str = "ctr_util";
        let member = |id: &str, name: &str, parent: Option<&str>, rank: u64| {
            let mut sv = sym(id, name, CTR, false, format!("fn {name}() {{}}"), rank);
            sv.parent_id = parent.map(Into::into);
            sv.rehash();
            sv
        };
        let mut m0 = Model {
            syms: BTreeMap::new(),
            ctrs: BTreeMap::from([(
                CTR.into(),
                Container::new(CTR, "rust", "module", "axum/src/util.rs", false),
            )]),
        };
        for sv in [
            member("impl_percent", "PercentDecodedStr", None, 1),
            member("percent_new", "new", Some("impl_percent"), 2),
            member("impl_map", "MapIntoResponse", None, 3),
            member("map_new", "new", Some("impl_map"), 4),
        ] {
            m0.syms.insert(sv.symbol_id.clone(), sv);
        }
        let s0 = m0.snapshot();
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        let root = store.ensure_root(s0.clone(), "main").unwrap();
        store.cas_ref("b1", None, root.clone()).unwrap();

        // b1 diverges (overlay index): a third top-level `new` and a `from_parts` on impl_map.
        let mut m1 = m0.clone();
        for sv in [
            member("free_new", "new", None, 5),
            member("map_from_parts", "from_parts", Some("impl_map"), 6),
        ] {
            m1.syms.insert(sv.symbol_id.clone(), sv);
        }
        let s1 = m1.snapshot();
        commit_on(&mut store, "b1", &root, &s0, &s1);
        assert_eq!(overlays_at(&store, &s1.snapshot_id), ["b1"]);
        // main moves on, so the root snapshot is no longer any ref's HEAD index.
        let mut m2 = m0.clone();
        m2.edit("impl_percent", "main");
        let s2 = m2.snapshot();
        commit_on(&mut store, "main", &root, &s0, &s2);

        let key = |name: &str, parent: Option<&str>| ScopeKey {
            container_id: CTR.into(),
            parent_id: parent.map(Into::into),
            namespace: "value".into(),
            display_name: name.into(),
        };
        let own = |id: &str| BTreeSet::from([id.to_string()]);
        for (label, sid) in [
            ("historical root", &s0.snapshot_id),
            ("main HEAD", &s2.snapshot_id),
            ("b1 overlay", &s1.snapshot_id),
        ] {
            let hit = |k: &ScopeKey, exclude: &BTreeSet<SymbolId>| {
                store
                    .find_scope_collision_in_snapshot(sid, k, exclude)
                    .unwrap()
            };
            // Editing either `new` in place: only its own row matches its key.
            assert_eq!(
                hit(&key("new", Some("impl_percent")), &own("percent_new")),
                None,
                "{label}: PercentDecodedStr::new vs MapIntoResponse::new"
            );
            assert_eq!(
                hit(&key("new", Some("impl_map")), &own("map_new")),
                None,
                "{label}: MapIntoResponse::new vs PercentDecodedStr::new"
            );
            // A second `new` in the SAME impl still collides.
            assert_eq!(
                hit(&key("new", Some("impl_percent")), &BTreeSet::new()).as_deref(),
                Some("percent_new"),
                "{label}"
            );
            assert_eq!(
                hit(&key("new", Some("impl_map")), &BTreeSet::new()).as_deref(),
                Some("map_new"),
                "{label}"
            );
        }
        // Rows only the overlay holds are parent-checked too.
        let at_b1 = |k: &ScopeKey| {
            store
                .find_scope_collision_in_snapshot(&s1.snapshot_id, k, &BTreeSet::new())
                .unwrap()
        };
        assert_eq!(at_b1(&key("new", None)).as_deref(), Some("free_new"));
        assert_eq!(
            at_b1(&key("from_parts", Some("impl_map"))).as_deref(),
            Some("map_from_parts")
        );
        assert_eq!(at_b1(&key("from_parts", Some("impl_percent"))), None);
        assert_eq!(
            store
                .find_scope_collision_in_snapshot(
                    &s2.snapshot_id,
                    &key("new", None),
                    &BTreeSet::new()
                )
                .unwrap(),
            None,
            "main never saw b1's top-level `new`"
        );
    }

    /// Edge shapes on a small repository: identical edits on `main` and a branch (main ends up
    /// materialized), a branch forked from a diverged branch then committing (the shared overlay
    /// is copied), and a base whose last ref leaves (full `cas_ref` and `delete_ref` of `main`)
    /// while overlays still layer on it: kept, read exactly, then reclaimed with its last overlay.
    #[test]
    fn identical_edits_shared_overlays_and_orphaned_bases_stay_exact() {
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        let m0 = model(240, 20);
        let s0 = m0.snapshot();
        let root = store.ensure_root(s0.clone(), "main").unwrap();
        let mut heads: BTreeMap<String, (CommitId, Model)> = BTreeMap::new();
        heads.insert("main".into(), (root.clone(), m0.clone()));
        let mut oracles = BTreeMap::new();

        // Identical edit: b1 first (overlay), then main reaches the same snapshot and advances
        // its materialized index in place; the redundant overlay is dropped.
        store.cas_ref("b1", None, root.clone()).unwrap();
        let mut same = m0.clone();
        same.edit("sym_00003", "twin");
        let s_same = same.snapshot();
        let b1 = commit_on(&mut store, "b1", &root, &s0, &s_same);
        assert_eq!(overlays_at(&store, &s_same.snapshot_id), ["b1"]);
        let main1 = commit_on(&mut store, "main", &root, &s0, &s_same);
        assert_eq!(materialized_at(&store, &s_same.snapshot_id), ["main"]);
        assert!(overlays_at(&store, &s_same.snapshot_id).is_empty());
        heads.insert("b1".into(), (b1, same.clone()));
        heads.insert("main".into(), (main1.clone(), same.clone()));
        assert_parity(&store, &heads, &mut oracles, true, "twin");

        // b2 diverges, b3 forks from b2 (sharing its overlay), then b3 commits: copied.
        store.cas_ref("b2", None, main1.clone()).unwrap();
        let mut m2 = same.clone();
        m2.move_to("sym_00021", &ctr_id(5));
        m2.kill("sym_00042");
        m2.create("new_0", "ctr_new", "b2");
        m2.ctrs.insert(
            "ctr_new".into(),
            Container::new("ctr_new", "rust", "module", "src/ctr_new.rs", false),
        );
        let s2 = m2.snapshot();
        let b2 = commit_on(&mut store, "b2", &main1, &s_same, &s2);
        store.cas_ref("b3", None, b2.clone()).unwrap();
        heads.insert("b2".into(), (b2.clone(), m2.clone()));
        heads.insert("b3".into(), (b2.clone(), m2.clone()));
        assert_parity(&store, &heads, &mut oracles, true, "b3 shares b2");
        let mut m3 = m2.clone();
        m3.rename_ctr(&ctr_id(5), "src/moved.rs");
        m3.edit("sym_00005", "b3");
        let s3 = m3.snapshot();
        let b3 = commit_on(&mut store, "b3", &b2, &s2, &s3);
        assert_eq!(overlays_at(&store, &s2.snapshot_id), ["b2"]);
        assert_eq!(overlays_at(&store, &s3.snapshot_id), ["b3"]);
        heads.insert("b3".into(), (b3, m3));
        assert_parity(&store, &heads, &mut oracles, true, "b3 diverged from b2");

        // main moves by a full `cas_ref` (merge-like) to the root: its old index is kept as the
        // base of b2 / b3 although no ref sits on it anymore.
        store.cas_ref("main", Some(&main1), root.clone()).unwrap();
        heads.insert("main".into(), (root.clone(), m0.clone()));
        assert_eq!(
            materialized_at(&store, &s_same.snapshot_id),
            ["main"],
            "b1 still at the twin snapshot"
        );
        store.delete_ref("b1").unwrap();
        heads.remove("b1");
        assert_eq!(
            materialized_at(&store, &s_same.snapshot_id),
            ["main"],
            "kept as a base"
        );
        assert_parity(&store, &heads, &mut oracles, true, "orphaned base");
        assert_eq!(store.gc_sweep(), 0, "the base's snapshot is a root");
        assert_parity(&store, &heads, &mut oracles, true, "orphaned base after gc");

        // main itself is deleted: overlays keep their bases; deleting them reclaims everything.
        store.delete_ref("main").unwrap();
        heads.remove("main");
        assert_parity(&store, &heads, &mut oracles, true, "main deleted");
        for b in ["b2", "b3"] {
            store.delete_ref(b).unwrap();
            heads.remove(b);
            assert_parity(&store, &heads, &mut oracles, true, b);
        }
        for table in [
            "head_refs_synced",
            "head_overlays",
            "head_overlay_masks",
            "head_symbols",
        ] {
            assert_eq!(
                count(&store, &format!("SELECT COUNT(*) FROM {table}")),
                0,
                "{table}"
            );
        }
    }

    // ── Pinned-base overlays (#284, `models/pinned_indexes.qnt`) ──────────────────────────────

    /// [`commit_on`] whose commit releases (`release`) / ignores (`exclude`) the committing tx's
    /// own pins, returning the store's verdict instead of unwrapping it.
    fn try_commit_pinned(
        store: &mut SqliteStore,
        parent: &str,
        old: &Snapshot,
        new: &Snapshot,
        release: &[String],
        exclude: &[String],
    ) -> Result<CommitId, StoreError> {
        let delta_symbols: BTreeMap<SymbolId, SymbolVersion> = new
            .symbols
            .iter()
            .filter(|(id, sv)| {
                old.symbols.get(*id).map(|o| &o.version_hash) != Some(&sv.version_hash)
            })
            .map(|(id, sv)| (id.clone(), sv.clone()))
            .collect();
        let delta_containers: BTreeMap<ContainerId, Container> = new
            .containers
            .iter()
            .filter(|(id, c)| {
                old.containers.get(*id).map(|o| &o.container_hash) != Some(&c.container_hash)
            })
            .map(|(id, c)| (id.clone(), c.clone()))
            .collect();
        let commit = Commit::new(
            vec![parent.to_string()],
            new.snapshot_id.clone(),
            "main",
            store.get_commit(parent).map_or(1, |p| p.seq + 1),
            delta_symbols.keys().cloned().collect(),
        );
        store.commit_delta_full(DeltaCommit {
            ref_name: "main",
            expected_parent_commit: parent,
            parent_snapshot_id: &old.snapshot_id,
            new_snapshot_id: &new.snapshot_id,
            commit: &commit,
            delta_symbols: &delta_symbols,
            delta_containers: &delta_containers,
            deleted_containers: &BTreeSet::new(),
            pins: CommitPins { release, exclude },
        })
    }

    fn pins_on(store: &SqliteStore, sid: &str) -> Vec<String> {
        store
            .conn()
            .prepare("SELECT pin_id FROM gc_pins WHERE snapshot_id = ?1 ORDER BY pin_id")
            .unwrap()
            .query_map(params![sid], |r| r.get(0))
            .unwrap()
            .collect::<Result<_, _>>()
            .unwrap()
    }

    /// Agent A pins `S0`; agent B advances `main` past it twice. `S0` keeps ONE shared overlay
    /// (also for a second pin) that answers exactly like a fresh `S0` index, and the overlay goes
    /// with the last pin (`unpin`, then `narrow_pin`).
    #[test]
    fn pinned_base_keeps_one_shared_overlay_until_its_last_pin_goes() {
        let mut m = model(96, 8);
        let m0 = m.clone();
        let s0 = m.snapshot();
        let o0 = oracle(&s0, &m0);
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        let c0 = store.ensure_root(s0.clone(), "main").unwrap();
        store.pin_snapshot("tx:a", s0.snapshot_id.clone()).unwrap();
        store.pin_snapshot("tx:b", s0.snapshot_id.clone()).unwrap();

        m.edit("sym_00005", "b1");
        m.kill("sym_00011");
        m.rename_ctr(&ctr_id(2), "src/moved.rs");
        let s1 = m.snapshot();
        let m1 = m.clone();
        let c1 = commit_on(&mut store, "main", &c0, &s0, &s1);
        assert_eq!(
            overlays_at(&store, &s0.snapshot_id).len(),
            1,
            "one shared overlay"
        );
        assert!(store.has_head_index(&s0.snapshot_id).unwrap());
        assert_eq!(reads(&store, &s0.snapshot_id, &m0), o0);
        assert_eq!(reads(&store, &s1.snapshot_id, &m1), oracle(&s1, &m1));

        m.edit("sym_00042", "b2");
        m.create("new_0", &ctr_id(1), "b2");
        let s2 = m.snapshot();
        commit_on(&mut store, "main", &c1, &s1, &s2);
        assert_eq!(overlays_at(&store, &s0.snapshot_id).len(), 1);
        assert!(
            overlays_at(&store, &s1.snapshot_id).is_empty(),
            "S1 is unpinned"
        );
        assert_eq!(reads(&store, &s0.snapshot_id, &m0), o0);
        assert_eq!(reads(&store, &s2.snapshot_id, &m), oracle(&s2, &m));
        assert_bookkeeping(&store, "pinned");

        store.unpin("tx:a");
        assert_eq!(
            overlays_at(&store, &s0.snapshot_id).len(),
            1,
            "tx:b still pins S0"
        );
        store.narrow_pin("tx:b", s2.snapshot_id.clone()).unwrap();
        assert!(
            overlays_at(&store, &s0.snapshot_id).is_empty(),
            "last pin gone"
        );
        assert_eq!(store.stats().head_overlays, 0);
        assert_eq!(reads(&store, &s0.snapshot_id, &m0), o0, "exact fallback");
        assert_bookkeeping(&store, "unpinned");
    }

    /// A tx committing with its own pin released atomically leaves no overlay behind, however
    /// many sequential commits land on `main`; an excluded (lease) pin is ignored, not released.
    #[test]
    fn sequential_single_agent_commits_create_no_throwaway_overlays() {
        let mut m = model(64, 8);
        let mut prev = m.snapshot();
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        let mut head = store.ensure_root(prev.clone(), "main").unwrap();
        for i in 0..6 {
            let own = [format!("tx:local:{i}")];
            let lease = [format!("tx_lease_{i}")];
            store
                .pin_snapshot(&own[0], prev.snapshot_id.clone())
                .unwrap();
            store
                .pin_snapshot(&lease[0], prev.snapshot_id.clone())
                .unwrap();
            m.edit(&format!("sym_{:05}", i * 3), &format!("s{i}"));
            let next = m.snapshot();
            head = try_commit_pinned(&mut store, &head, &prev, &next, &own, &lease).unwrap();
            assert_eq!(
                store.stats().head_overlays,
                0,
                "commit {i}: no throwaway overlay"
            );
            assert_eq!(pins_on(&store, &prev.snapshot_id), [lease[0].clone()]);
            store.unpin(&lease[0]);
            assert_eq!(store.stats().active_pins, 0);
            prev = next;
        }
        assert_eq!(reads(&store, &prev.snapshot_id, &m), oracle(&prev, &m));
    }

    /// A lost CAS rolls the whole commit back, including the release of the tx's own pin: the
    /// pin and the shared overlay of its base both survive, still reading exactly.
    #[test]
    fn failed_commit_keeps_the_committing_txs_pin_and_pinned_overlay() {
        let mut m = model(64, 8);
        let m0 = m.clone();
        let s0 = m.snapshot();
        let o0 = oracle(&s0, &m0);
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        let c0 = store.ensure_root(s0.clone(), "main").unwrap();
        let own = ["tx:a".to_string()];
        store.pin_snapshot(&own[0], s0.snapshot_id.clone()).unwrap();
        m.edit("sym_00005", "b");
        let s1 = m.snapshot();
        commit_on(&mut store, "main", &c0, &s0, &s1);
        assert_eq!(overlays_at(&store, &s0.snapshot_id).len(), 1);

        // Agent A's commit still expects `c0`: refused, nothing written, its pin intact.
        let mut a = m.clone();
        a.edit("sym_00042", "a");
        let sa = a.snapshot();
        let err = try_commit_pinned(&mut store, &c0, &s0, &sa, &own, &[]).unwrap_err();
        assert!(matches!(err, StoreError::CasFailed { .. }), "{err:?}");
        assert_eq!(pins_on(&store, &s0.snapshot_id), own);
        assert_eq!(overlays_at(&store, &s0.snapshot_id).len(), 1);
        assert_eq!(reads(&store, &s0.snapshot_id, &m0), o0);
        assert!(!store.has_snapshot(&sa.snapshot_id));
        assert_eq!(store.gc_sweep(), 0, "S0 is still pinned");
        assert_eq!(reads(&store, &s0.snapshot_id, &m0), o0);
    }

    /// A pin-only overlay that outgrew the overlay budget is dropped (reads fall back exactly)
    /// rather than ever costing a full materialized copy.
    #[test]
    fn oversized_pin_only_overlay_is_dropped_not_materialized() {
        let n = usize::try_from(OVERLAY_MIN_MATERIALIZE_ROWS).unwrap() + 64;
        let mut m = model(n, 64);
        let s0 = m.snapshot();
        let mut store = SqliteStore::open_in_memory(0).unwrap();
        let c0 = store.ensure_root(s0.clone(), "main").unwrap();
        store.pin_snapshot("tx:a", s0.snapshot_id.clone()).unwrap();
        for i in 0..n {
            m.edit(&format!("sym_{i:05}"), "all");
        }
        let s1 = m.snapshot();
        commit_on(&mut store, "main", &c0, &s0, &s1);
        assert!(
            overlays_at(&store, &s0.snapshot_id).is_empty(),
            "over budget"
        );
        assert_eq!(
            materialized_at(&store, &s0.snapshot_id),
            Vec::<String>::new()
        );
        assert_eq!(store.stats().head_indexes, 1, "only main's index");
        assert!(!store.has_head_index(&s0.snapshot_id).unwrap());
        assert_eq!(
            store
                .get_symbol_in_snapshot(&s0.snapshot_id, "sym_00007")
                .unwrap(),
            s0.symbols.get("sym_00007").cloned()
        );
    }
}

#[cfg(test)]
mod schema_version_tests {
    use super::{ReadPool, SCHEMA_VERSION, SqliteStore};
    use rusqlite::{Connection, OpenFlags};
    use sace_engine::StoreError;
    use sace_model::{Container, Contract, Snapshot, SymbolVersion};
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicU64, Ordering};

    struct TempDb(PathBuf);

    impl TempDb {
        fn new(label: &str) -> Self {
            static SEQ: AtomicU64 = AtomicU64::new(0);
            let seq = SEQ.fetch_add(1, Ordering::Relaxed);
            Self(std::env::temp_dir().join(format!(
                "sace-schema-version-{label}-{}-{seq}.db",
                std::process::id()
            )))
        }

        fn path(&self) -> &Path {
            &self.0
        }

        fn sidecar(&self, suffix: &str) -> PathBuf {
            let mut p = self.0.clone().into_os_string();
            p.push(suffix);
            PathBuf::from(p)
        }
    }

    impl Drop for TempDb {
        fn drop(&mut self) {
            for suffix in ["", "-wal", "-shm"] {
                let _ = std::fs::remove_file(self.sidecar(suffix));
            }
        }
    }

    fn read_user_version(path: &Path) -> i64 {
        let conn = Connection::open_with_flags(path, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap();
        conn.query_row("PRAGMA user_version", [], |r| r.get(0))
            .unwrap()
    }

    fn sample_snapshot() -> Snapshot {
        let mut sv = SymbolVersion {
            symbol_id: "sym_greet".into(),
            alive: true,
            language: "rust".into(),
            kind: "function".into(),
            display_name: "greet".into(),
            namespace: "value".into(),
            container_id: "ctr_lib".into(),
            parent_id: None,
            visibility: "pub".into(),
            body: "pub fn greet() -> &'static str { \"hello\" }".into(),
            doc: String::new(),
            contract: Contract::new("rust", "pub fn greet() -> &'static str;"),
            refs: BTreeSet::new(),
            order_rank: 1,
            body_hash: String::new(),
            version_hash: String::new(),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        };
        sv.rehash();
        let mut syms = BTreeMap::new();
        syms.insert(sv.symbol_id.clone(), sv);
        let mut ctrs = BTreeMap::new();
        ctrs.insert(
            "ctr_lib".into(),
            Container::new("ctr_lib", "rust", "module", "src/lib.rs", false),
        );
        Snapshot::from_maps(syms, ctrs)
    }

    #[test]
    fn new_db_stamps_schema_version_and_reopens_cleanly() {
        assert_eq!(SCHEMA_VERSION, 1);

        // In-memory store stamps SCHEMA_VERSION.
        let mem = SqliteStore::open_in_memory(4).unwrap();
        let mem_ver: i64 = mem
            .conn()
            .query_row("PRAGMA user_version", [], |r| r.get(0))
            .unwrap();
        assert_eq!(mem_ver, i64::from(SCHEMA_VERSION));

        // File-backed store stamps SCHEMA_VERSION and reopens cleanly across all openers.
        let tmp = TempDb::new("fresh");
        let snap = sample_snapshot();
        let root_cid = {
            let mut store = SqliteStore::open(tmp.path(), 4).unwrap();
            store.ensure_root(snap.clone(), "main").unwrap()
        };
        assert_eq!(read_user_version(tmp.path()), i64::from(SCHEMA_VERSION));

        let reopened = SqliteStore::open(tmp.path(), 4).unwrap();
        let (commit, got) = reopened.head_snapshot("main").unwrap();
        assert_eq!(commit.commit_id, root_cid);
        assert_eq!(got.snapshot_id, snap.snapshot_id);
        drop(reopened);

        let reader = SqliteStore::open_status_reader(tmp.path()).unwrap();
        assert_eq!(reader.status_ref_head("main").unwrap(), Some(root_cid));
        drop(reader);

        let pool = ReadPool::open(tmp.path(), 2).unwrap();
        assert_eq!(pool.len(), 2);
        assert_eq!(read_user_version(tmp.path()), i64::from(SCHEMA_VERSION));
    }

    #[test]
    fn legacy_v0_db_upgrades_in_place_and_readers_accept_v0_and_v1() {
        let tmp = TempDb::new("legacy_v0");
        let snap = sample_snapshot();
        let root_cid = {
            let mut store = SqliteStore::open(tmp.path(), 4).unwrap();
            store.ensure_root(snap.clone(), "main").unwrap()
        };

        // Simulate a legacy pre-versioning database (`PRAGMA user_version = 0`).
        {
            let conn = Connection::open(tmp.path()).unwrap();
            conn.execute_batch("PRAGMA user_version = 0; PRAGMA wal_checkpoint(TRUNCATE);")
                .unwrap();
        }
        assert_eq!(read_user_version(tmp.path()), 0);

        // Read-only openers accept v0 without modifying `PRAGMA user_version`.
        {
            let reader = SqliteStore::open_status_reader(tmp.path()).unwrap();
            assert_eq!(
                reader.status_ref_head("main").unwrap(),
                Some(root_cid.clone())
            );
            assert_eq!(reader.status_symbol_count(&snap.snapshot_id).unwrap(), 1);
        }
        {
            let pool = ReadPool::open(tmp.path(), 2).unwrap();
            assert_eq!(pool.len(), 2);
        }
        assert_eq!(
            read_user_version(tmp.path()),
            0,
            "read-only openers must not write PRAGMA user_version"
        );

        // Writer open upgrades 0 -> 1 in place with zero data loss.
        {
            let store = SqliteStore::open(tmp.path(), 4).unwrap();
            let (commit, got) = store.head_snapshot("main").unwrap();
            assert_eq!(commit.commit_id, root_cid);
            assert_eq!(got.snapshot_id, snap.snapshot_id);
            assert_eq!(
                got.symbols.get("sym_greet").unwrap().body,
                "pub fn greet() -> &'static str { \"hello\" }"
            );
            assert_eq!(
                got.containers.get("ctr_lib").unwrap().path_meta,
                "src/lib.rs"
            );
        }
        assert_eq!(read_user_version(tmp.path()), i64::from(SCHEMA_VERSION));

        // Read-only openers also open the upgraded v1 DB cleanly.
        {
            let reader = SqliteStore::open_status_reader(tmp.path()).unwrap();
            assert_eq!(reader.status_ref_head("main").unwrap(), Some(root_cid));
            assert_eq!(reader.status_symbol_count(&snap.snapshot_id).unwrap(), 1);
        }
        {
            let pool = ReadPool::open(tmp.path(), 2).unwrap();
            assert_eq!(pool.len(), 2);
        }
    }

    #[test]
    fn future_schema_version_refused_by_writer_and_readers_without_mutation() {
        let tmp = TempDb::new("future_v99");
        {
            let conn = Connection::open(tmp.path()).unwrap();
            conn.execute_batch(
                "CREATE TABLE future_sentinel (k TEXT PRIMARY KEY);
                 INSERT INTO future_sentinel VALUES ('untouched');
                 PRAGMA user_version = 99;",
            )
            .unwrap();
        }
        let before = std::fs::read(tmp.path()).unwrap();

        let assert_future_err = |err: StoreError, label: &str| {
            assert!(
                matches!(err, StoreError::Backend(_)),
                "{label}: expected StoreError::Backend, got {err:?}"
            );
            let msg = err.to_string();
            assert!(
                msg.contains("v99") && msg.contains(&format!("v{SCHEMA_VERSION}")),
                "{label}: expected version numbers in error, got: {msg}"
            );
            assert!(
                msg.to_ascii_lowercase().contains("upgrade"),
                "{label}: expected upgrade guidance in error, got: {msg}"
            );
        };

        assert_future_err(
            SqliteStore::open(tmp.path(), 4).unwrap_err(),
            "SqliteStore::open",
        );
        assert_future_err(
            SqliteStore::open_with_pool(tmp.path(), 4, 2).unwrap_err(),
            "SqliteStore::open_with_pool",
        );
        assert_future_err(
            SqliteStore::open_status_reader(tmp.path()).unwrap_err(),
            "SqliteStore::open_status_reader",
        );
        assert_future_err(
            ReadPool::open(tmp.path(), 2).err().unwrap(),
            "ReadPool::open",
        );

        assert_eq!(
            std::fs::read(tmp.path()).unwrap(),
            before,
            "refused future DB must not be modified on disk"
        );
        assert!(
            !tmp.sidecar("-wal").exists() && !tmp.sidecar("-shm").exists(),
            "refused future DB must not have WAL sidecar files created"
        );
        assert_eq!(read_user_version(tmp.path()), 99);
    }

    #[test]
    fn negative_schema_version_refused_without_mutation() {
        let tmp = TempDb::new("negative_v");
        {
            let conn = Connection::open(tmp.path()).unwrap();
            conn.execute_batch("CREATE TABLE sentinel (x INTEGER); PRAGMA user_version = -1;")
                .unwrap();
        }
        let before = std::fs::read(tmp.path()).unwrap();

        for (label, err) in [
            (
                "SqliteStore::open",
                SqliteStore::open(tmp.path(), 4).unwrap_err(),
            ),
            (
                "SqliteStore::open_status_reader",
                SqliteStore::open_status_reader(tmp.path()).unwrap_err(),
            ),
            (
                "ReadPool::open",
                ReadPool::open(tmp.path(), 2).err().unwrap(),
            ),
        ] {
            assert!(
                matches!(err, StoreError::Backend(_)),
                "{label}: expected StoreError::Backend, got {err:?}"
            );
            let msg = err.to_string();
            assert!(
                msg.contains("-1"),
                "{label}: expected invalid version in error, got: {msg}"
            );
        }

        assert_eq!(
            std::fs::read(tmp.path()).unwrap(),
            before,
            "refused negative-version DB must not be modified on disk"
        );
    }
}

mod status;

#[cfg(test)]
mod git_sync_atomic_tests {
    //! #246: `commit_git_sync` lands the commit, the ref CAS, `git_sha -> commit` and the Git
    //! cursor in ONE `BEGIN IMMEDIATE` transaction: all of it or none of it.

    use super::*;
    use sace_engine::store::commit_snapshot_onto_recording_git;
    use sace_model::Contract;

    const SHA_A: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const SHA_B: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const TRACKING: &str = "origin-main";

    fn snapshot(body: &str) -> Snapshot {
        let mut sv = SymbolVersion {
            symbol_id: "sym_alpha".into(),
            alive: true,
            language: "rust".into(),
            kind: "function".into(),
            display_name: "alpha_fn".into(),
            namespace: "value".into(),
            container_id: "ctr_a".into(),
            parent_id: None,
            visibility: "pub".into(),
            body: body.into(),
            doc: String::new(),
            contract: Contract::new("rust", "fn alpha_fn();"),
            refs: BTreeSet::new(),
            order_rank: 0,
            body_hash: String::new(),
            version_hash: String::new(),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        };
        sv.rehash();
        let mut ctr = Container::new("ctr_a", "rust", "module", "src/a.rs", false);
        ctr.members.push(sv.symbol_id.clone());
        ctr.rehash();
        Snapshot::from_maps(
            BTreeMap::from([(sv.symbol_id.clone(), sv)]),
            BTreeMap::from([(ctr.container_id.clone(), ctr)]),
        )
    }

    /// A store whose tracking ref sits at a root commit synced from Git `SHA_A`.
    fn synced_store() -> (SqliteStore, Commit, Snapshot) {
        let mut store = SqliteStore::open_in_memory(4).unwrap();
        let root_snap = snapshot("fn alpha_fn() {}");
        let root = store.ensure_root(root_snap, TRACKING).unwrap();
        store.record_git_sha(SHA_A, &root).unwrap();
        store.record_git_ref_cursor(TRACKING, SHA_A, &root).unwrap();
        let (commit, snap) = store.head_snapshot(TRACKING).unwrap();
        (store, commit, snap)
    }

    fn next_commit(parent: &Commit) -> (Snapshot, Commit) {
        let next = snapshot("fn alpha_fn() { changed(); }");
        let commit = Commit::new(
            vec![parent.commit_id.clone()],
            next.snapshot_id.clone(),
            "git-sync:bbbbbbb",
            parent.seq + 1,
            BTreeSet::from(["sym_alpha".to_string()]),
        );
        (next, commit)
    }

    /// Nothing of the second sync is visible: ref, cursor and SHA map are exactly as before.
    fn assert_untouched(store: &SqliteStore, head: &str, root: &str, attempted: &str) {
        assert_eq!(store.get_ref(TRACKING).unwrap(), head);
        assert_eq!(
            store.get_git_ref_cursor(TRACKING).unwrap(),
            Some((SHA_A.to_string(), root.to_string()))
        );
        assert_eq!(store.resolve_git_sha(SHA_B).unwrap(), None);
        assert!(store.get_commit(attempted).is_err(), "commit row leaked");
    }

    #[test]
    fn a_successful_sync_moves_ref_cursor_and_sha_together() {
        let (mut store, root, root_snap) = synced_store();
        let (next, commit) = next_commit(&root);
        let landed = commit_snapshot_onto_recording_git(
            &mut store,
            TRACKING,
            Some((&root, &root_snap)),
            next,
            commit,
            Some(SHA_B),
        )
        .unwrap();
        assert_eq!(store.get_ref(TRACKING).unwrap(), landed.commit_id);
        assert_eq!(
            store.get_git_ref_cursor(TRACKING).unwrap(),
            Some((SHA_B.to_string(), landed.commit_id.clone()))
        );
        assert_eq!(
            store.resolve_git_sha(SHA_B).unwrap(),
            Some(landed.commit_id)
        );
    }

    #[test]
    fn a_lost_cas_records_nothing() {
        let (mut store, root, root_snap) = synced_store();
        // Another writer moved the tracking ref after this sync read its HEAD.
        let other = Commit::new(
            vec![root.commit_id.clone()],
            root.snapshot_id.clone(),
            "other",
            root.seq + 1,
            BTreeSet::new(),
        );
        let other_id = store.put_commit(other).unwrap();
        store
            .cas_ref(TRACKING, Some(&root.commit_id), other_id.clone())
            .unwrap();
        let (next, commit) = next_commit(&root);
        let attempted = commit.commit_id.clone();
        let error = commit_snapshot_onto_recording_git(
            &mut store,
            TRACKING,
            Some((&root, &root_snap)),
            next,
            commit,
            Some(SHA_B),
        )
        .unwrap_err();
        assert!(matches!(error, StoreError::CasFailed { .. }), "{error:?}");
        assert_untouched(&store, &other_id, &root.commit_id, &attempted);

        // The plain-CAS landing (snapshot and commit already stored) rolls back the same way.
        let (next, commit) = next_commit(&root);
        store.put_snapshot(next).unwrap();
        let cid = store.put_commit(commit).unwrap();
        let error = store
            .commit_git_sync(
                GitSyncLanding::Ref {
                    ref_name: TRACKING,
                    expected: Some(&root.commit_id),
                    commit_id: &cid,
                },
                SHA_B,
            )
            .unwrap_err();
        assert!(matches!(error, StoreError::CasFailed { .. }), "{error:?}");
        assert_eq!(store.get_ref(TRACKING).unwrap(), other_id);
        assert_eq!(store.resolve_git_sha(SHA_B).unwrap(), None);
    }

    /// A failure AFTER the ref CAS inside the transaction (here an injected abort on the cursor
    /// write, standing in for a crash) rolls the commit and the ref back with it: the old
    /// two-step code left the ref moved with a stale cursor (and an un-GC'd `\0` intent row).
    #[test]
    fn a_failure_after_the_cas_rolls_everything_back() {
        let (mut store, root, root_snap) = synced_store();
        store
            .conn()
            .execute_batch(
                "CREATE TRIGGER inject_crash BEFORE INSERT ON git_ref_cursors \
                 BEGIN SELECT RAISE(ABORT, 'injected crash'); END;",
            )
            .unwrap();
        let (next, commit) = next_commit(&root);
        let attempted = commit.commit_id.clone();
        let error = commit_snapshot_onto_recording_git(
            &mut store,
            TRACKING,
            Some((&root, &root_snap)),
            next.clone(),
            commit.clone(),
            Some(SHA_B),
        )
        .unwrap_err();
        assert!(error.to_string().contains("injected crash"), "{error}");
        assert_untouched(&store, &root.commit_id, &root.commit_id, &attempted);
        assert_eq!(
            store.head_snapshot(TRACKING).unwrap().1.snapshot_id,
            root_snap.snapshot_id,
            "the HEAD index moved without its ref"
        );

        store
            .conn()
            .execute_batch("DROP TRIGGER inject_crash;")
            .unwrap();
        let landed = commit_snapshot_onto_recording_git(
            &mut store,
            TRACKING,
            Some((&root, &root_snap)),
            next,
            commit,
            Some(SHA_B),
        )
        .unwrap();
        assert_eq!(
            store.get_git_ref_cursor(TRACKING).unwrap(),
            Some((SHA_B.to_string(), landed.commit_id))
        );
    }

    #[test]
    fn a_malformed_sha_is_refused_before_anything_lands() {
        let (mut store, root, root_snap) = synced_store();
        let (next, commit) = next_commit(&root);
        let attempted = commit.commit_id.clone();
        let error = commit_snapshot_onto_recording_git(
            &mut store,
            TRACKING,
            Some((&root, &root_snap)),
            next,
            commit,
            Some("not-a-sha"),
        )
        .unwrap_err();
        assert!(
            error.to_string().contains("not a git commit SHA"),
            "{error}"
        );
        assert_untouched(&store, &root.commit_id, &root.commit_id, &attempted);
    }

    /// Pre-#246 databases hold `\0sace.git-sync:<commit>:<ref>` rows. Opening retires them: one
    /// whose commit is its ref's HEAD while the cursor lags is promoted first; every one is
    /// deleted, and no Git sync writes a new one.
    #[test]
    fn legacy_intent_rows_are_promoted_then_deleted_on_open() {
        let path =
            std::env::temp_dir().join(format!("sace-git-sync-legacy-{}.db", std::process::id()));
        let _ = std::fs::remove_file(&path);
        let (root, next_id) = {
            let mut store = SqliteStore::open(&path, 4).unwrap();
            let root = store
                .ensure_root(snapshot("fn alpha_fn() {}"), TRACKING)
                .unwrap();
            store.record_git_ref_cursor(TRACKING, SHA_A, &root).unwrap();
            let root_commit = store.get_commit(&root).unwrap();
            let (next, commit) = next_commit(&root_commit);
            store.put_snapshot(next).unwrap();
            let next_id = store.put_commit(commit).unwrap();
            // The old code: intent row, CAS, then a crash before the cursor write.
            store
                .record_git_ref_cursor(
                    &format!("\0sace.git-sync:{next_id}:{TRACKING}"),
                    SHA_B,
                    &next_id,
                )
                .unwrap();
            store
                .cas_ref(TRACKING, Some(&root), next_id.clone())
                .unwrap();
            // An abandoned attempt (lost CAS): never promoted.
            store
                .record_git_ref_cursor(&format!("\0sace.git-sync:{root}:other-ref"), SHA_B, &root)
                .unwrap();
            (root, next_id)
        };
        let store = SqliteStore::open(&path, 4).unwrap();
        assert_eq!(
            store.get_git_ref_cursor(TRACKING).unwrap(),
            Some((SHA_B.to_string(), next_id.clone()))
        );
        assert_eq!(store.resolve_git_sha(SHA_B).unwrap(), Some(next_id.clone()));
        let legacy: i64 = store
            .conn()
            .query_row(
                "SELECT COUNT(*) FROM git_ref_cursors \
                 WHERE substr(CAST(ref_name AS BLOB), 1, 1) = X'00'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(legacy, 0);
        assert_eq!(store.get_git_ref_cursor("other-ref").unwrap(), None);
        drop(store);
        let _ = root;
        for suffix in ["", "-wal", "-shm"] {
            let mut p = path.as_os_str().to_owned();
            p.push(suffix);
            let _ = std::fs::remove_file(p);
        }
    }
}
