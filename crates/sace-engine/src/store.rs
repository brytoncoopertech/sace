//! Content-addressed MVCC DAG storage, CAS refs, and GC snapshot pinning (§2.6, §5.5, §7).
//!
//! Matches `proofs/SACE/GC.lean`:
//! - `gc_sweep` deletes every snapshot not reachable from `refs ∪ gc_pins`.
//! - `rebase_pin` atomically pins the new snapshot BEFORE releasing the old pin.

use crate::graph_audit::{ContainerTally, UnresolvedEdge};
use sace_model::{
    Commit, CommitId, Container, ContainerId, RefName, RuntimeEdge, Snapshot, SnapshotId, SymbolId,
    SymbolVersion, VersionHash,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use thiserror::Error;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum StoreError {
    #[error("ref not found: {0}")]
    RefNotFound(String),
    #[error("commit not found: {0}")]
    CommitNotFound(String),
    #[error("snapshot not found: {0}")]
    SnapshotNotFound(String),
    /// The storage backend itself failed (I/O, SQL, codec). Never silently swallowed.
    #[error("storage backend error: {0}")]
    Backend(String),
    #[error("CAS failed on ref {ref_name}: expected {expected:?}, actual {actual:?}")]
    CasFailed {
        ref_name: String,
        expected: Option<CommitId>,
        actual: Option<CommitId>,
    },
}

/// One atomic O(k) delta commit (see [`ObjectStore::commit_delta_full`]): the full provenance
/// tuple of `models/delta.qnt` `commitDelta`, plus tombstoned container deletions.
#[derive(Debug, Clone, Copy)]
pub struct DeltaCommit<'a> {
    pub ref_name: &'a str,
    pub expected_parent_commit: &'a str,
    pub parent_snapshot_id: &'a str,
    pub new_snapshot_id: &'a str,
    pub commit: &'a Commit,
    pub delta_symbols: &'a BTreeMap<SymbolId, SymbolVersion>,
    pub delta_containers: &'a BTreeMap<ContainerId, Container>,
    /// Containers absent from the new snapshot (still intact in every parent snapshot).
    pub deleted_containers: &'a BTreeSet<ContainerId>,
    /// GC pins held by the committing tx itself (`models/pinned_indexes.qnt`).
    pub pins: CommitPins<'a>,
}

/// GC pins (`pin_snapshot` ids) the committing tx holds on its own behalf (#284).
///
/// A store that keeps read indexes for pinned snapshots (`SqliteStore`'s pinned overlays) must
/// not keep one alive for the committing tx: it is closing. `release` pins are dropped in the
/// SAME atomic step as a landed commit (a refused / lost-CAS commit keeps them, so the open tx
/// stays GC-safe); `exclude` pins belong to another record the host closes right after (a
/// durable lease row) and are only ignored, never released here. Stores without such indexes
/// release `release` after the commit lands and otherwise ignore both.
#[derive(Debug, Clone, Copy, Default)]
pub struct CommitPins<'a> {
    /// Released atomically with a landed commit.
    pub release: &'a [String],
    /// Ignored when deciding which snapshots still need a pinned read index.
    pub exclude: &'a [String],
}

impl<'a> CommitPins<'a> {
    /// No pin is the committing tx's own (Git syncs, ref fast-forwards, tests).
    pub const NONE: CommitPins<'static> = CommitPins {
        release: &[],
        exclude: &[],
    };

    /// Pins released by (`release`) a landed commit.
    #[must_use]
    pub const fn releasing(release: &'a [String]) -> Self {
        CommitPins {
            release,
            exclude: &[],
        }
    }

    /// Whether `pin_id` is one of the committing tx's own pins.
    #[must_use]
    pub fn owns(&self, pin_id: &str) -> bool {
        self.release.iter().chain(self.exclude).any(|p| p == pin_id)
    }
}

/// How a Git sync's commit reaches its ref (see [`ObjectStore::commit_git_sync`]).
#[derive(Debug, Clone, Copy)]
pub enum GitSyncLanding<'a> {
    /// An O(k) delta commit ([`ObjectStore::commit_delta_full`]): snapshot rows, commit and ref
    /// CAS.
    Delta(DeltaCommit<'a>),
    /// The snapshot and commit are already stored (content-addressed, unreachable until the ref
    /// moves); only the ref CAS remains ([`ObjectStore::cas_ref`]).
    Ref {
        ref_name: &'a str,
        expected: Option<&'a str>,
        commit_id: &'a str,
    },
}

impl GitSyncLanding<'_> {
    /// The ref this landing moves; it is also the ref whose Git cursor is recorded.
    #[must_use]
    pub fn ref_name(&self) -> &str {
        match self {
            Self::Delta(delta) => delta.ref_name,
            Self::Ref { ref_name, .. } => ref_name,
        }
    }

    /// The commit the ref points at once landed.
    #[must_use]
    pub fn commit_id(&self) -> &str {
        match self {
            Self::Delta(delta) => &delta.commit.commit_id,
            Self::Ref { commit_id, .. } => commit_id,
        }
    }
}

/// A full lowercase-normalized Git commit SHA (at least 7 hex digits), else
/// `StoreError::Backend`. The check every `record_git_sha` / `record_git_ref_cursor` applies.
///
/// # Errors
///
/// `StoreError::Backend` naming `git_sha` when it is not hex or shorter than 7 digits.
pub fn normalized_git_sha(git_sha: &str) -> Result<String, StoreError> {
    let sha = git_sha.trim().to_ascii_lowercase();
    if sha.len() < 7 || !sha.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(StoreError::Backend(format!(
            "not a git commit SHA: `{git_sha}`"
        )));
    }
    Ok(sha)
}

/// Export receipt (#56): the provenance a symbol version carried in the SACE snapshot that was
/// exported to Git (`export_git`, `slice_pr` materialize). When that exact
/// `(symbol_id, version_hash)` comes back through `sync_from_git` (e.g. a GitHub squash / rebase
/// merge of the exported PR), the sync restores this provenance instead of stamping a fresh
/// `git-sync` commit, so the round-tripped version stays causally BEFORE any newer local edit.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ExportProvenance {
    pub body_commit: CommitId,
    pub meta_commit: CommitId,
    pub last_commit: CommitId,
}

impl ExportProvenance {
    /// The provenance `sv` carries.
    pub fn of(sv: &SymbolVersion) -> Self {
        Self {
            body_commit: sv.body_commit.clone(),
            meta_commit: sv.meta_commit.clone(),
            last_commit: sv.last_commit.clone(),
        }
    }
}

/// Abstract deterministic object & ref store (backed by `MemoryStore` for DST, `SQLite` WAL in prod).
pub trait ObjectStore: Send + Sync {
    fn put_snapshot(&mut self, snapshot: Snapshot) -> Result<SnapshotId, StoreError>;
    fn get_snapshot(&self, id: &str) -> Result<Snapshot, StoreError>;
    fn has_snapshot(&self, id: &str) -> bool;

    fn put_commit(&mut self, commit: Commit) -> Result<CommitId, StoreError>;
    fn get_commit(&self, id: &str) -> Result<Commit, StoreError>;

    fn get_ref(&self, name: &str) -> Result<CommitId, StoreError>;
    fn list_refs(&self) -> BTreeMap<RefName, CommitId>;
    /// Atomically remove ref `name`, returning the commit it pointed at (`RefNotFound` when
    /// absent). Its commits / snapshots stay until `gc_sweep` finds them unreachable from
    /// `refs ∪ gc_pins`. Default: unsupported (backends that never delete refs).
    fn delete_ref(&mut self, name: &str) -> Result<CommitId, StoreError> {
        Err(StoreError::Backend(format!(
            "delete_ref({name}) is not supported by this store"
        )))
    }
    fn cas_ref(
        &mut self,
        name: &str,
        expected: Option<&str>,
        new_commit: CommitId,
    ) -> Result<(), StoreError>;

    /// Compute reflexive-transitive ancestor set of `commit_id` in the commit DAG.
    fn ancestors(&self, commit_id: &str) -> Result<BTreeSet<CommitId>, StoreError>;

    /// Register a GC pin on `snapshot_id` under `pin_id` (may hold multiple snapshots during rebase).
    ///
    /// Fallible on purpose: a pin that silently failed to persist would let `gc_sweep` reclaim a
    /// snapshot an open transaction still reads (the GC-safety invariant of `models/gc.qnt`).
    fn pin_snapshot(&mut self, pin_id: &str, snapshot_id: SnapshotId) -> Result<(), StoreError>;
    /// Replace `pin_id`'s pinned set with solely `keep_snapshot` (step 2 of `rebase_tx`).
    /// On error the previous pin set is left intact (still GC-safe).
    fn narrow_pin(&mut self, pin_id: &str, keep_snapshot: SnapshotId) -> Result<(), StoreError>;
    /// Release all pins held by `pin_id` (on commit or abort).
    ///
    /// Best-effort and infallible by design: it runs on error paths where the original error
    /// must win, and a failed unpin only LEAKS a pin (retains storage), never breaks GC safety.
    fn unpin(&mut self, pin_id: &str);

    /// Offline mark-and-sweep GC: remove all snapshots not reachable from active refs or GC pins.
    /// Returns the number of reclaimed snapshots.
    fn gc_sweep(&mut self) -> usize;

    // ── O(1) / O(k) RAM Point-Indexed Query Methods (SACE v3 §7, `proofs/SACE/Memory.lean`) ──
    // Default implementations delegate to `get_snapshot` for tiny in-memory DST stores;
    // `SqliteStore` overrides every one to query SQLite WAL indexes directly without loading
    // 100k-symbol snapshots into Rust RAM!

    fn get_symbol_in_snapshot(
        &self,
        snapshot_id: &str,
        symbol_id: &str,
    ) -> Result<Option<SymbolVersion>, StoreError> {
        let snap = self.get_snapshot(snapshot_id)?;
        Ok(snap.symbols.get(symbol_id).cloned())
    }

    fn get_symbols_in_snapshot(
        &self,
        snapshot_id: &str,
        symbol_ids: &BTreeSet<SymbolId>,
    ) -> Result<BTreeMap<SymbolId, SymbolVersion>, StoreError> {
        if symbol_ids.is_empty() {
            return Ok(BTreeMap::new());
        }
        let snap = self.get_snapshot(snapshot_id)?;
        let mut out = BTreeMap::new();
        for sid in symbol_ids {
            if let Some(sv) = snap.symbols.get(sid) {
                out.insert(sid.clone(), sv.clone());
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
        let snap = self.get_snapshot(snapshot_id)?;
        let mut out = BTreeMap::new();
        for sid in symbol_ids {
            if let Some(sv) = snap.symbols.get(sid) {
                out.insert(sid.clone(), sv.version_hash.clone());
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
        let snap = self.get_snapshot(snapshot_id)?;
        let q = query.to_lowercase();
        Ok(snap
            .live_symbols()
            .filter(|(_, sv)| sv.display_name.to_lowercase().contains(&q))
            .take(limit)
            .map(|(_, sv)| sv.clone())
            .collect())
    }

    fn list_containers_in_snapshot(
        &self,
        snapshot_id: &str,
        prefix: &str,
    ) -> Result<Vec<Container>, StoreError> {
        let snap = self.get_snapshot(snapshot_id)?;
        Ok(snap
            .containers
            .values()
            .filter(|c| c.path_meta.starts_with(prefix))
            .cloned()
            .collect())
    }

    fn container_members_in_snapshot(
        &self,
        snapshot_id: &str,
        container_id: &str,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        let snap = self.get_snapshot(snapshot_id)?;
        Ok(snap
            .live_symbols()
            .filter(|(_, sv)| sv.container_id == container_id)
            .map(|(_, sv)| sv.clone())
            .collect())
    }

    /// Every container `path_meta` of `snapshot_id` (`SqliteStore`: one indexed column scan on a
    /// synced HEAD, no blob decoding).
    fn container_paths_in_snapshot(
        &self,
        snapshot_id: &str,
    ) -> Result<BTreeSet<String>, StoreError> {
        Ok(self
            .list_containers_in_snapshot(snapshot_id, "")?
            .into_iter()
            .map(|c| c.path_meta)
            .collect())
    }

    /// Number of containers in `snapshot_id` (`SqliteStore`: one `COUNT(*)` on a synced HEAD).
    fn container_count_in_snapshot(&self, snapshot_id: &str) -> Result<usize, StoreError> {
        Ok(self.list_containers_in_snapshot(snapshot_id, "")?.len())
    }

    /// Load ONLY `seed_containers` plus their transitive dependency closure (`refs` + `dep_order`)
    /// so Phase-1 advisory validation never loads an entire 100k-symbol monorepo into RAM.
    fn get_closure_snapshot(
        &self,
        snapshot_id: &str,
        _seed_containers: &BTreeSet<ContainerId>,
    ) -> Result<Snapshot, StoreError> {
        self.get_snapshot(snapshot_id)
    }

    /// Load these containers and their live members, without following dependency edges.
    fn get_container_slice(
        &self,
        snapshot_id: &str,
        container_ids: &BTreeSet<ContainerId>,
    ) -> Result<Snapshot, StoreError> {
        let containers = self.get_containers_in_snapshot(snapshot_id, container_ids)?;
        let mut symbols = BTreeMap::new();
        for cid in containers.keys() {
            for symbol in self.container_members_in_snapshot(snapshot_id, cid)? {
                symbols.insert(symbol.symbol_id.clone(), symbol);
            }
        }
        Ok(Snapshot {
            snapshot_id: snapshot_id.to_string(),
            containers,
            symbols,
        })
    }

    /// Fetch specific containers by id from `snapshot_id` (O(k) RAM).
    fn get_containers_in_snapshot(
        &self,
        snapshot_id: &str,
        container_ids: &BTreeSet<ContainerId>,
    ) -> Result<BTreeMap<ContainerId, Container>, StoreError> {
        if container_ids.is_empty() {
            return Ok(BTreeMap::new());
        }
        let snap = self.get_snapshot(snapshot_id)?;
        let mut out = BTreeMap::new();
        for cid in container_ids {
            if let Some(c) = snap.containers.get(cid) {
                out.insert(cid.clone(), c.clone());
            }
        }
        Ok(out)
    }

    /// Reverse-dependency lookup: all live `symbol_id`s referencing `target_id` (or with
    /// `parent_id == Some(target_id)`) in `snapshot_id`. Uses `head_edges` B-tree index in
    /// `SqliteStore` for O(deg) sub-millisecond lookups even on 300k+ symbol repos!
    fn reverse_callers_in_snapshot(
        &self,
        snapshot_id: &str,
        target_id: &str,
    ) -> Result<BTreeSet<SymbolId>, StoreError> {
        let snap = self.get_snapshot(snapshot_id)?;
        let mut out = BTreeSet::new();
        for sv in snap.symbols.values() {
            if !sv.alive {
                continue;
            }
            if sv
                .refs
                .iter()
                .any(|e| e.to == target_id && e.kind != sace_model::EdgeKind::Unresolved)
                || sv.parent_id.as_deref() == Some(target_id)
            {
                out.insert(sv.symbol_id.clone());
            }
        }
        Ok(out)
    }

    /// O(1) namespace-aware scope collision check against live symbols in `snapshot_id`.
    /// Returns any live `symbol_id` matching `(container_id, parent_id, namespace, display_name)` other than `exclude`.
    fn find_scope_collision_in_snapshot(
        &self,
        snapshot_id: &str,
        key: &sace_model::ScopeKey,
        exclude: &BTreeSet<SymbolId>,
    ) -> Result<Option<SymbolId>, StoreError> {
        let snap = self.get_snapshot(snapshot_id)?;
        for (other_id, other) in snap.live_symbols() {
            if !exclude.contains(other_id) && &other.scope_key() == key {
                return Ok(Some(other_id.clone()));
            }
        }
        Ok(None)
    }

    /// The live container owning `path` (`path_meta`) in `snapshot_id`, if any. `SqliteStore`
    /// answers from the `(snapshot, path_meta)` index in O(1) even on 60k-file repos.
    fn find_container_by_path_in_snapshot(
        &self,
        snapshot_id: &str,
        path: &str,
    ) -> Result<Option<ContainerId>, StoreError> {
        Ok(self
            .list_containers_in_snapshot(snapshot_id, path)?
            .into_iter()
            .find(|c| c.path_meta == path)
            .map(|c| c.container_id))
    }

    /// One container under a path prefix, used to check directory existence.
    fn find_container_by_path_prefix(
        &self,
        snapshot_id: &str,
        prefix: &str,
    ) -> Result<Option<ContainerId>, StoreError> {
        Ok(self
            .list_containers_in_snapshot(snapshot_id, prefix)?
            .into_iter()
            .next()
            .map(|c| c.container_id))
    }

    /// Live symbols with one of these exact names, including qualified names ending in it.
    fn symbols_named_in_snapshot(
        &self,
        snapshot_id: &str,
        names: &BTreeSet<String>,
    ) -> Result<BTreeMap<SymbolId, SymbolVersion>, StoreError> {
        let mut out = BTreeMap::new();
        for name in names {
            for sv in self.search_symbols_in_snapshot(snapshot_id, name, usize::MAX)? {
                if sv.display_name == *name
                    || ["::", "."].iter().any(|sep| {
                        sv.display_name
                            .rsplit_once(sep)
                            .is_some_and(|(_, tail)| tail == name)
                    })
                {
                    out.insert(sv.symbol_id.clone(), sv);
                }
            }
        }
        Ok(out)
    }

    /// Substring grep across live symbol bodies without materializing a full snapshot in RAM.
    fn grep_in_snapshot(
        &self,
        snapshot_id: &str,
        pattern: &str,
        limit: usize,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        let snap = self.get_snapshot(snapshot_id)?;
        Ok(snap
            .live_symbols()
            .filter(|(_, sv)| sv.body.contains(pattern))
            .take(limit)
            .map(|(_, sv)| sv.clone())
            .collect())
    }

    /// Grep within a path prefix, applying the prefix before the result limit.
    fn grep_filtered_in_snapshot(
        &self,
        snapshot_id: &str,
        pattern: &str,
        path_prefix: &str,
        limit: usize,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        if path_prefix.is_empty() {
            return self.grep_in_snapshot(snapshot_id, pattern, limit);
        }
        let mut hits = BTreeMap::new();
        for c in self.list_containers_in_snapshot(snapshot_id, path_prefix)? {
            for sv in self.container_members_in_snapshot(snapshot_id, &c.container_id)? {
                if sv.body.contains(pattern) {
                    hits.insert(sv.symbol_id.clone(), sv);
                }
            }
        }
        Ok(hits.into_values().take(limit).collect())
    }

    /// A SUPERSET of the containers whose projected text can differ between
    /// `base_snapshot_id` and `target_snapshot_id`, computed WITHOUT loading either snapshot, or
    /// `None` when the store cannot bound it cheaply (callers then diff full snapshots with
    /// `slice::text_changed_containers`). A superset is harmless (every candidate is re-checked);
    /// a subset would silently drop a file, so implementations return `None` when unsure.
    ///
    /// `SqliteStore` answers in `O(k)` by walking the delta chain from `target` back to `base`.
    fn changed_containers_between(
        &self,
        _base_snapshot_id: &str,
        _target_snapshot_id: &str,
    ) -> Result<Option<BTreeSet<ContainerId>>, StoreError> {
        Ok(None)
    }

    /// Ranked natural-language (BM25) search over split symbol names, container paths, contract
    /// surfaces and docs (`crate::search`). Best hit first; ties broken by `symbol_id`.
    /// `SqliteStore` answers from its `head_search_fts` FTS5 index in `O(k)`; this default ranks
    /// an in-memory snapshot.
    fn search_symbols_bm25_in_snapshot(
        &self,
        snapshot_id: &str,
        query: &str,
        filter: &crate::search::SearchFilter,
    ) -> Result<Vec<crate::search::ScoredSymbol>, StoreError> {
        let snap = self.get_snapshot(snapshot_id)?;
        Ok(crate::search::bm25_rank_snapshot(&snap, query, filter))
    }

    /// Case-insensitive display-name substring search (the `search_symbols` exact mode) with
    /// optional `kind` / container-path-prefix filters applied BEFORE `limit`.
    fn search_symbols_filtered_in_snapshot(
        &self,
        snapshot_id: &str,
        query: &str,
        filter: &crate::search::SearchFilter,
    ) -> Result<Vec<SymbolVersion>, StoreError> {
        if filter.kind.is_none() && filter.path_prefix.is_none() {
            return self.search_symbols_in_snapshot(snapshot_id, query, filter.limit);
        }
        let snap = self.get_snapshot(snapshot_id)?;
        let q = query.to_lowercase();
        Ok(snap
            .live_symbols()
            .map(|(_, sv)| sv)
            .filter(|sv| sv.display_name.to_lowercase().contains(&q))
            .filter(|sv| {
                let path = snap
                    .containers
                    .get(&sv.container_id)
                    .map_or("", |c| c.path_meta.as_str());
                filter.accepts(sv, path)
            })
            .take(filter.limit)
            .cloned()
            .collect())
    }

    /// Number of `Unresolved` dependency edges among live symbols of `snapshot_id`, and how many
    /// of those name `target_name` (an unresolved edge's `to` holds the unresolved identifier /
    /// import specifier). Lets `callers` report when reverse-lookup coverage is incomplete.
    fn unresolved_edge_stats_in_snapshot(
        &self,
        snapshot_id: &str,
        target_name: &str,
    ) -> Result<(usize, usize), StoreError> {
        let snap = self.get_snapshot(snapshot_id)?;
        let mut total = 0usize;
        let mut matching = 0usize;
        for (_, sv) in snap.live_symbols() {
            for e in &sv.refs {
                if e.kind == sace_model::EdgeKind::Unresolved {
                    total += 1;
                    if crate::search::unresolved_names_target(&e.to, target_name) {
                        matching += 1;
                    }
                }
            }
        }
        Ok((total, matching))
    }

    /// Persist observed-runtime call edges (`run_tests(record_runtime_edges: true)`) BESIDE the
    /// static graph: symbol versions, hashes and snapshots are untouched. Re-recording an edge with
    /// the same `(from, to, observed_by)` re-points its `commit_id`. Returns the number of edges
    /// written. Default: unsupported (`Backend` error).
    fn record_runtime_edges(&mut self, _edges: &[RuntimeEdge]) -> Result<usize, StoreError> {
        Err(StoreError::Backend(
            "this store does not persist observed runtime edges".into(),
        ))
    }

    /// Every recorded runtime edge INTO `target_id` (any snapshot; callers filter liveness).
    fn runtime_edges_to(&self, _target_id: &str) -> Result<Vec<RuntimeEdge>, StoreError> {
        Ok(Vec::new())
    }

    /// Number of recorded runtime edges.
    fn runtime_edge_count(&self) -> Result<usize, StoreError> {
        Ok(0)
    }

    /// Per-container resolved / unresolved / marker edge counts of `snapshot_id` (`graph_health`).
    /// `SqliteStore` answers from its materialized HEAD indexes; this default scans the snapshot.
    fn edge_tallies_in_snapshot(
        &self,
        snapshot_id: &str,
    ) -> Result<Vec<ContainerTally>, StoreError> {
        Ok(crate::graph_audit::snapshot_tallies(
            &self.get_snapshot(snapshot_id)?,
        ))
    }

    /// Every non-marker unresolved edge of a live symbol in a container under `path_prefix`,
    /// sorted by `(path, from_id, to_name)` (`list_unresolved`).
    fn unresolved_edges_in_snapshot(
        &self,
        snapshot_id: &str,
        path_prefix: &str,
    ) -> Result<Vec<UnresolvedEdge>, StoreError> {
        Ok(crate::graph_audit::snapshot_unresolved(
            &self.get_snapshot(snapshot_id)?,
            path_prefix,
        ))
    }

    /// Record that Git commit `git_sha` (full lowercase hex SHA) is the source of SACE commit
    /// `commit_id` (`--import`, `sync_from_git`), so every `ref` parameter also accepts the Git
    /// SHA. Re-recording a SHA re-points it. Default: not persisted (no-op).
    fn record_git_sha(&mut self, _git_sha: &str, _commit_id: &str) -> Result<(), StoreError> {
        Ok(())
    }

    /// The SACE commit recorded for a Git SHA or an unambiguous hex prefix of one (callers pass
    /// at least 7 hex chars). `Ok(None)` when nothing matches; `Err(StoreError::Backend)` naming
    /// the candidates when the prefix is ambiguous. Default: nothing recorded.
    fn resolve_git_sha(&self, _sha_or_prefix: &str) -> Result<Option<CommitId>, StoreError> {
        Ok(None)
    }

    /// Record that tracking ref `ref_name` was last synced from Git commit `git_sha` (full hex
    /// SHA) and that SACE commit `commit_id` holds that sync (#55). `pull_from_git` and
    /// `sync_from_git` resume from this cursor when no explicit `from` is given. Re-recording a
    /// ref moves its cursor. Default: not persisted (no-op).
    fn record_git_ref_cursor(
        &mut self,
        _ref_name: &str,
        _git_sha: &str,
        _commit_id: &str,
    ) -> Result<(), StoreError> {
        Ok(())
    }

    /// The `(git_sha, commit_id)` cursor last recorded for `ref_name` by
    /// [`Self::record_git_ref_cursor`]. Default: nothing recorded.
    fn get_git_ref_cursor(
        &self,
        _ref_name: &str,
    ) -> Result<Option<(String, CommitId)>, StoreError> {
        Ok(None)
    }

    /// Record export receipts (#56): `(symbol_id, version_hash, provenance)` of every symbol
    /// version written to Git by an export. Re-recording a key re-points it. Side table only:
    /// snapshots, hashes and refs are untouched. Default: not persisted (no-op), which is
    /// fail-closed (`sync_from_git` then stamps fresh provenance as before).
    fn record_export_provenance(
        &mut self,
        _receipts: &[(SymbolId, VersionHash, ExportProvenance)],
    ) -> Result<(), StoreError> {
        Ok(())
    }

    /// The export receipt for exactly `(symbol_id, version_hash)`, if one was recorded.
    fn lookup_export_provenance(
        &self,
        _symbol_id: &str,
        _version_hash: &str,
    ) -> Result<Option<ExportProvenance>, StoreError> {
        Ok(None)
    }

    /// Whether this store supports true O(k) atomic delta commits (`commit_delta`).
    fn supports_delta_commit(&self) -> bool {
        false
    }

    /// Atomically persist a delta snapshot (`parent_snapshot_id` + ONLY `k` changed symbols/containers),
    /// update materialized HEAD indexes (`head_symbols`, `head_containers`, `head_edges`, FTS5),
    /// persist `commit`, and CAS `ref_name` from `expected_parent_commit` -> `commit.commit_id` —
    /// all inside a single atomic transaction (O(k) RAM, O(k) disk, < 5 ms on 300k+ symbols!).
    #[expect(
        clippy::too_many_arguments,
        reason = "O(k) delta commit takes the full provenance tuple; mirrors `models/delta.qnt` commitDelta"
    )]
    fn commit_delta(
        &mut self,
        _ref_name: &str,
        _expected_parent_commit: &str,
        _parent_snapshot_id: &str,
        _new_snapshot_id: SnapshotId,
        _commit: Commit,
        _delta_symbols: &BTreeMap<SymbolId, SymbolVersion>,
        _delta_containers: &BTreeMap<ContainerId, Container>,
    ) -> Result<CommitId, StoreError> {
        Err(StoreError::SnapshotNotFound(
            "delta commit unsupported on this store".into(),
        ))
    }

    /// [`Self::commit_delta`] that may also delete containers (`delete_container`). The default
    /// forwards to `commit_delta` when nothing is deleted and refuses otherwise, so stores that
    /// predate container deletion keep working unchanged.
    fn commit_delta_full(&mut self, delta: DeltaCommit<'_>) -> Result<CommitId, StoreError> {
        if !delta.deleted_containers.is_empty() {
            return Err(StoreError::Backend(
                "container deletion is unsupported by this store's commit_delta".into(),
            ));
        }
        let cid = self.commit_delta(
            delta.ref_name,
            delta.expected_parent_commit,
            delta.parent_snapshot_id,
            delta.new_snapshot_id.to_string(),
            delta.commit.clone(),
            delta.delta_symbols,
            delta.delta_containers,
        )?;
        // Landed: the committing tx's own pins go (a failed commit returned above, keeping them).
        for pin in delta.pins.release {
            self.unpin(pin);
        }
        Ok(cid)
    }

    /// Land a Git sync (#246) as ONE step: the commit write / ref CAS of `landing`, then
    /// [`Self::record_git_sha`] (`git_sha` -> the landed commit) and
    /// [`Self::record_git_ref_cursor`] (the landed ref resumes from `git_sha`). This is the
    /// single-step `publish` of `proofs/SACE/GitExportSafety.lean`: either all of it is visible or
    /// none of it, so a crash or a lost CAS can never leave a ref whose Git cursor names an older
    /// sync (or a cursor naming a commit no ref reached).
    ///
    /// Durable stores override this with one transaction (`SqliteStore`: `BEGIN IMMEDIATE ...
    /// COMMIT`). The default is sequential: the SHA is validated first, so for an in-memory store
    /// nothing can fail after the CAS succeeded, and a failed CAS records nothing.
    ///
    /// # Errors
    ///
    /// `StoreError::CasFailed` when the ref moved (nothing is recorded), `StoreError::Backend`
    /// for a malformed SHA, or the store's own write error.
    fn commit_git_sync(
        &mut self,
        landing: GitSyncLanding<'_>,
        git_sha: &str,
    ) -> Result<CommitId, StoreError> {
        let sha = normalized_git_sha(git_sha)?;
        let commit_id = match landing {
            GitSyncLanding::Delta(delta) => self.commit_delta_full(delta)?,
            GitSyncLanding::Ref {
                ref_name,
                expected,
                commit_id,
            } => {
                self.cas_ref(ref_name, expected, commit_id.to_owned())?;
                commit_id.to_owned()
            }
        };
        self.record_git_sha(&sha, &commit_id)?;
        self.record_git_ref_cursor(landing.ref_name(), &sha, &commit_id)?;
        Ok(commit_id)
    }
}

/// Deterministic in-memory MVCC store for DST, property tests, and fast unit tests.
#[derive(Debug, Default, Clone)]
pub struct MemoryStore {
    snapshots: BTreeMap<SnapshotId, Snapshot>,
    commits: BTreeMap<CommitId, Commit>,
    refs: BTreeMap<RefName, CommitId>,
    pins: BTreeMap<String, BTreeSet<SnapshotId>>,
    /// Observed-runtime call edges keyed by `(from, to, observed_by)`.
    runtime_edges: BTreeMap<(SymbolId, SymbolId, String), RuntimeEdge>,
    /// Git SHA -> SACE commit (`record_git_sha`).
    git_shas: BTreeMap<String, CommitId>,
    /// Tracking ref -> `(git_sha, commit_id)` cursor (`record_git_ref_cursor`, #55).
    git_ref_cursors: BTreeMap<RefName, (String, CommitId)>,
    /// Export receipts keyed by `(symbol_id, version_hash)` (#56).
    export_receipts: BTreeMap<(SymbolId, VersionHash), ExportProvenance>,
}

impl MemoryStore {
    pub fn new() -> Self {
        Self::default()
    }

    /// Initialize a repository with an initial root snapshot and a `main` ref.
    pub fn init_with_root(root_snapshot: Snapshot, ref_name: &str) -> (Self, CommitId) {
        let mut store = Self::new();
        let snap_id = store.insert_snapshot(root_snapshot);
        let root_commit = Commit::new(vec![], snap_id, "system", 0, BTreeSet::new());
        let cid = store.insert_commit(root_commit);
        // A fresh store has no refs, so this is the `expected = None` CAS that always succeeds.
        store.refs.insert(ref_name.to_string(), cid.clone());
        (store, cid)
    }

    /// Helper: current snapshot pointed to by `ref_name`.
    pub fn head_snapshot(&self, ref_name: &str) -> Result<(Commit, Snapshot), StoreError> {
        let cid = self.get_ref(ref_name)?;
        let commit = self.get_commit(&cid)?;
        let snap = self.get_snapshot(&commit.snapshot_id)?;
        Ok((commit, snap))
    }

    pub fn snapshot_count(&self) -> usize {
        self.snapshots.len()
    }

    fn insert_snapshot(&mut self, mut snapshot: Snapshot) -> SnapshotId {
        if snapshot.snapshot_id.is_empty() {
            snapshot.compute_id();
        }
        let id = snapshot.snapshot_id.clone();
        self.snapshots.entry(id.clone()).or_insert(snapshot);
        id
    }

    fn insert_commit(&mut self, commit: Commit) -> CommitId {
        let id = commit.commit_id.clone();
        self.commits.entry(id.clone()).or_insert(commit);
        id
    }
}

impl ObjectStore for MemoryStore {
    fn put_snapshot(&mut self, snapshot: Snapshot) -> Result<SnapshotId, StoreError> {
        Ok(self.insert_snapshot(snapshot))
    }

    fn record_runtime_edges(&mut self, edges: &[RuntimeEdge]) -> Result<usize, StoreError> {
        for e in edges {
            self.runtime_edges.insert(
                (e.from.clone(), e.to.clone(), e.observed_by.clone()),
                e.clone(),
            );
        }
        Ok(edges.len())
    }

    fn runtime_edges_to(&self, target_id: &str) -> Result<Vec<RuntimeEdge>, StoreError> {
        Ok(self
            .runtime_edges
            .values()
            .filter(|e| e.to == target_id)
            .cloned()
            .collect())
    }

    fn record_git_sha(&mut self, git_sha: &str, commit_id: &str) -> Result<(), StoreError> {
        let sha = normalized_git_sha(git_sha)?;
        self.git_shas.insert(sha, commit_id.to_string());
        Ok(())
    }

    fn resolve_git_sha(&self, sha_or_prefix: &str) -> Result<Option<CommitId>, StoreError> {
        let prefix = sha_or_prefix.trim().to_ascii_lowercase();
        if prefix.is_empty() || !prefix.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Ok(None);
        }
        let hits: Vec<(&String, &CommitId)> = self
            .git_shas
            .range(prefix.clone()..)
            .take_while(|(sha, _)| sha.starts_with(&prefix))
            .take(3)
            .collect();
        match hits.as_slice() {
            [] => Ok(None),
            [(_, cid)] => Ok(Some((*cid).clone())),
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
        let sha = normalized_git_sha(git_sha)?;
        self.git_ref_cursors
            .insert(ref_name.to_string(), (sha, commit_id.to_string()));
        Ok(())
    }

    fn get_git_ref_cursor(&self, ref_name: &str) -> Result<Option<(String, CommitId)>, StoreError> {
        Ok(self.git_ref_cursors.get(ref_name).cloned())
    }

    fn runtime_edge_count(&self) -> Result<usize, StoreError> {
        Ok(self.runtime_edges.len())
    }

    fn record_export_provenance(
        &mut self,
        receipts: &[(SymbolId, VersionHash, ExportProvenance)],
    ) -> Result<(), StoreError> {
        for (sid, vh, prov) in receipts {
            self.export_receipts
                .insert((sid.clone(), vh.clone()), prov.clone());
        }
        Ok(())
    }

    fn lookup_export_provenance(
        &self,
        symbol_id: &str,
        version_hash: &str,
    ) -> Result<Option<ExportProvenance>, StoreError> {
        Ok(self
            .export_receipts
            .get(&(symbol_id.to_string(), version_hash.to_string()))
            .cloned())
    }

    fn get_snapshot(&self, id: &str) -> Result<Snapshot, StoreError> {
        self.snapshots
            .get(id)
            .cloned()
            .ok_or_else(|| StoreError::SnapshotNotFound(id.to_string()))
    }

    fn get_container_slice(
        &self,
        snapshot_id: &str,
        container_ids: &BTreeSet<ContainerId>,
    ) -> Result<Snapshot, StoreError> {
        let snapshot = self
            .snapshots
            .get(snapshot_id)
            .ok_or_else(|| StoreError::SnapshotNotFound(snapshot_id.to_string()))?;
        Ok(Snapshot {
            snapshot_id: snapshot_id.to_string(),
            containers: container_ids
                .iter()
                .filter_map(|id| snapshot.containers.get(id).map(|c| (id.clone(), c.clone())))
                .collect(),
            symbols: snapshot
                .live_symbols()
                .filter(|(_, sv)| container_ids.contains(&sv.container_id))
                .map(|(id, sv)| (id.clone(), sv.clone()))
                .collect(),
        })
    }

    fn has_snapshot(&self, id: &str) -> bool {
        self.snapshots.contains_key(id)
    }

    fn put_commit(&mut self, commit: Commit) -> Result<CommitId, StoreError> {
        // `seq` is the commit generation number the bounded DAG walks rely on (#26).
        crate::dag::check_commit_seq(self, &commit)?;
        Ok(self.insert_commit(commit))
    }

    fn get_commit(&self, id: &str) -> Result<Commit, StoreError> {
        self.commits
            .get(id)
            .cloned()
            .ok_or_else(|| StoreError::CommitNotFound(id.to_string()))
    }

    fn get_ref(&self, name: &str) -> Result<CommitId, StoreError> {
        self.refs
            .get(name)
            .cloned()
            .ok_or_else(|| StoreError::RefNotFound(name.to_string()))
    }

    fn list_refs(&self) -> BTreeMap<RefName, CommitId> {
        self.refs.clone()
    }

    fn delete_ref(&mut self, name: &str) -> Result<CommitId, StoreError> {
        self.refs
            .remove(name)
            .ok_or_else(|| StoreError::RefNotFound(name.to_string()))
    }

    fn cas_ref(
        &mut self,
        name: &str,
        expected: Option<&str>,
        new_commit: CommitId,
    ) -> Result<(), StoreError> {
        let current = self.refs.get(name).map(String::as_str);
        if current != expected {
            return Err(StoreError::CasFailed {
                ref_name: name.to_string(),
                expected: expected.map(ToString::to_string),
                actual: current.map(ToString::to_string),
            });
        }
        self.refs.insert(name.to_string(), new_commit);
        Ok(())
    }

    fn ancestors(&self, commit_id: &str) -> Result<BTreeSet<CommitId>, StoreError> {
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        if !self.commits.contains_key(commit_id) {
            return Err(StoreError::CommitNotFound(commit_id.to_string()));
        }
        visited.insert(commit_id.to_string());
        queue.push_back(commit_id.to_string());
        while let Some(cid) = queue.pop_front() {
            if let Some(commit) = self.commits.get(&cid) {
                for parent in &commit.parents {
                    if visited.insert(parent.clone()) {
                        queue.push_back(parent.clone());
                    }
                }
            }
        }
        Ok(visited)
    }

    fn pin_snapshot(&mut self, pin_id: &str, snapshot_id: SnapshotId) -> Result<(), StoreError> {
        self.pins
            .entry(pin_id.to_string())
            .or_default()
            .insert(snapshot_id);
        Ok(())
    }

    fn narrow_pin(&mut self, pin_id: &str, keep_snapshot: SnapshotId) -> Result<(), StoreError> {
        let mut set = BTreeSet::new();
        set.insert(keep_snapshot);
        self.pins.insert(pin_id.to_string(), set);
        Ok(())
    }

    fn unpin(&mut self, pin_id: &str) {
        self.pins.remove(pin_id);
    }

    fn gc_sweep(&mut self) -> usize {
        let mut roots: BTreeSet<SnapshotId> = BTreeSet::new();
        // Every active ref's snapshot is a GC root (and callers can pin historical snapshots explicitly).
        for cid in self.refs.values() {
            if let Some(commit) = self.commits.get(cid) {
                roots.insert(commit.snapshot_id.clone());
            }
        }
        for pinned_set in self.pins.values() {
            for snap_id in pinned_set {
                roots.insert(snap_id.clone());
            }
        }
        let before = self.snapshots.len();
        self.snapshots.retain(|sid, _| roots.contains(sid));
        before - self.snapshots.len()
    }
}

/// The exact record-level difference `base -> next` of two full snapshots, in the shape
/// [`ObjectStore::commit_delta_full`] lands (see [`snapshot_delta`]).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SnapshotDelta {
    /// Every symbol of `next` that is new or whose record differs (whole-record `!=`, so fields
    /// outside `version_hash` such as `source_line` count too).
    pub symbols: BTreeMap<SymbolId, SymbolVersion>,
    /// Every container of `next` that is new or whose record differs.
    pub containers: BTreeMap<ContainerId, Container>,
    /// Containers of `base` absent from `next`.
    pub deleted_containers: BTreeSet<ContainerId>,
}

/// The [`SnapshotDelta`] turning `base` into `next`, or `None` when `next` drops a symbol record
/// of `base` outright (a delta can only upsert symbols; deletion is an `alive = false` record).
pub fn snapshot_delta(base: &Snapshot, next: &Snapshot) -> Option<SnapshotDelta> {
    if base
        .symbols
        .keys()
        .any(|sid| !next.symbols.contains_key(sid))
    {
        return None;
    }
    let symbols = next
        .symbols
        .iter()
        .filter(|(sid, sv)| base.symbols.get(*sid) != Some(*sv))
        .map(|(sid, sv)| (sid.clone(), sv.clone()))
        .collect();
    let containers = next
        .containers
        .iter()
        .filter(|(cid, c)| base.containers.get(*cid) != Some(*c))
        .map(|(cid, c)| (cid.clone(), c.clone()))
        .collect();
    let deleted_containers = base
        .containers
        .keys()
        .filter(|cid| !next.containers.contains_key(*cid))
        .cloned()
        .collect();
    Some(SnapshotDelta {
        symbols,
        containers,
        deleted_containers,
    })
}

/// Persist the full snapshot `next` as the snapshot of `commit` and advance `ref_name` from
/// `head` (`(commit, its snapshot)`; `None` = the ref must not exist yet) to `commit`.
///
/// On a store with O(k) delta commits this lands ONLY [`snapshot_delta`]`(head_snap, next)`
/// through [`ObjectStore::commit_delta_full`], so the materialized HEAD indexes advance in
/// `O(k)` instead of being rebuilt over every symbol by a full-snapshot `cas_ref`. The snapshot
/// keeps `next`'s content-hash id, so the stored snapshot, the commit (and its id) and every
/// HEAD query are identical to the legacy `put_snapshot` + `put_commit` + `cas_ref` path. That
/// path is still taken when the store has no delta commits, there is no head, `next` already
/// exists (e.g. a fast-forward merge onto an indexed branch snapshot, which `cas_ref` shares in
/// `O(1)`), or `next` drops a symbol record. Returns the persisted commit.
///
/// # Errors
/// Any store error; a lost ref race is `StoreError::CasFailed` and moves no ref.
pub fn commit_snapshot_onto(
    store: &mut dyn ObjectStore,
    ref_name: &str,
    head: Option<(&Commit, &Snapshot)>,
    next: Snapshot,
    commit: Commit,
) -> Result<Commit, StoreError> {
    commit_snapshot_onto_recording_git(store, ref_name, head, next, commit, None)
}

/// [`commit_snapshot_onto`] that, given `git_sha`, lands through
/// [`ObjectStore::commit_git_sync`]: the ref move, `git_sha -> commit` and the Git cursor of
/// `ref_name` become visible together (#246), never through a separate recovery record.
///
/// # Errors
///
/// Exactly those of [`commit_snapshot_onto`] and [`ObjectStore::commit_git_sync`].
pub fn commit_snapshot_onto_recording_git(
    store: &mut dyn ObjectStore,
    ref_name: &str,
    head: Option<(&Commit, &Snapshot)>,
    next: Snapshot,
    commit: Commit,
    git_sha: Option<&str>,
) -> Result<Commit, StoreError> {
    if let Some((head_commit, head_snap)) = head
        && store.supports_delta_commit()
        && !next.snapshot_id.is_empty()
        && head_snap.snapshot_id == head_commit.snapshot_id
        && !store.has_snapshot(&next.snapshot_id)
        && let Some(delta) = snapshot_delta(head_snap, &next)
    {
        let commit = Commit {
            snapshot_id: next.snapshot_id.clone(),
            ..commit
        };
        let delta_commit = DeltaCommit {
            ref_name,
            expected_parent_commit: &head_commit.commit_id,
            parent_snapshot_id: &head_snap.snapshot_id,
            new_snapshot_id: &next.snapshot_id,
            commit: &commit,
            delta_symbols: &delta.symbols,
            delta_containers: &delta.containers,
            deleted_containers: &delta.deleted_containers,
            pins: CommitPins::NONE,
        };
        match git_sha {
            Some(sha) => store.commit_git_sync(GitSyncLanding::Delta(delta_commit), sha)?,
            None => store.commit_delta_full(delta_commit)?,
        };
        return Ok(commit);
    }
    let snapshot_id = store.put_snapshot(next)?;
    let commit = Commit {
        snapshot_id,
        ..commit
    };
    let cid = store.put_commit(commit.clone())?;
    let expected = head.map(|(c, _)| c.commit_id.as_str());
    match git_sha {
        Some(sha) => {
            store.commit_git_sync(
                GitSyncLanding::Ref {
                    ref_name,
                    expected,
                    commit_id: &cid,
                },
                sha,
            )?;
        }
        None => store.cas_ref(ref_name, expected, cid)?,
    }
    Ok(commit)
}
