//! Optimistic two-phase commit engine + interactive `rebase_tx` (SACE v3 §5.1–§5.3).
//!
//! Directly implements EVERY guard proven in `proofs/SACE/Commit.lean`:
//! - Phase 1 (outside lock): scoped validation of `writes ∪ derived_writes ∪ impacted ∪ order_touched`
//! - Phase 2 (atomic critical section):
//!   1. Write conflict check (`HEAD[s].sym_ver == tx.base[s].sym_ver`)
//!   2. Scope/namespace collision check (`(container_id, parent_id, namespace, display_name)`)
//!   3. Container order-sensitivity staleness check (for `order_touched` + checked symbols' containers)
//!   4. Outgoing dependency face & `order_rank` staleness check for BOTH written symbols AND
//!      Phase-1-checked impacted dependents (Lean 4 multi-dependency interaction guard!)
//!   5. Incoming dependent version staleness check at `HEAD` (covers edited & newly created dependents)
//!   6. Bounded Phase 1 re-check retries on staleness; exact rejection otherwise
//! - Interactive `rebase_tx`: two-step pin-new-before-unpin-old rebase advancing `tx.base` to `HEAD`.

use crate::adapter::{LanguageAdapter, ValidationHints};
use crate::graph_audit::{UnresolvedRatchet, check_unresolved_ratchet};
use crate::store::{DeltaCommit, ObjectStore, StoreError};
use sace_model::{
    AgentId, Commit, CommitId, Container, ContainerId, Contract, Diagnostic, RefName, ScopeKey,
    Snapshot, SymbolId, SymbolVersion,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use thiserror::Error;

pub type TxId = u64;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum CommitError {
    #[error("{0}")]
    PolicyDenied(Box<sace_model::PolicyViolation>),
    #[error("repository policy unavailable: {0}")]
    PolicyUnavailable(String),
    #[error("transaction not found: {0}")]
    TxNotFound(TxId),
    #[error("storage error: {0}")]
    Store(#[from] StoreError),
    #[error("validation failed ({} diagnostics)", .0.len())]
    ValidationFailed(Vec<Diagnostic>),
    #[error("write conflict on symbols: {0:?}")]
    WriteConflict(Vec<SymbolId>),
    /// `key` is boxed: with `parent_id` (issue #278) an inline `ScopeKey` would make every
    /// `Result<_, CommitError>` in the workspace large.
    #[error("scope collision on {key} with live symbol {existing}")]
    ScopeCollision {
        key: Box<ScopeKey>,
        existing: SymbolId,
    },
    #[error("retries exhausted ({retries}) due to concurrent commits")]
    RetriesExhausted { retries: u32 },
    #[error("transaction {tx_id} exceeded max staged write limit ({limit})")]
    StageLimitExceeded { tx_id: TxId, limit: usize },
    #[error("adapter could not re-extract refs/contract of `{symbol_id}`: {message}")]
    AnalysisFailed {
        symbol_id: SymbolId,
        message: String,
    },
    /// A staged symbol or container operation targets a container that does not exist (or is
    /// already deleted) at `tx.base + staged`.
    #[error("container not found: {0}")]
    ContainerNotFound(ContainerId),
    /// Concurrent create / edit / delete of the same container, or a duplicate `path_meta`.
    #[error("container conflict on: {0:?}")]
    ContainerConflict(Vec<ContainerId>),
    /// `delete_container` without `cascade_symbols` on a container that still has live symbols.
    #[error("container `{container_id}` still has {} live symbols", live_symbols.len())]
    ContainerNotEmpty {
        container_id: ContainerId,
        live_symbols: Vec<SymbolId>,
    },
    /// Rejected container path (empty, absolute, `..` traversal, or NUL byte).
    #[error("invalid container path: {0}")]
    InvalidPath(String),
    /// `create_symbol` with a `symbol_id` that already exists at `tx.base + staged`.
    #[error("symbol already exists: {0}")]
    SymbolExists(SymbolId),
    /// `create_symbol` placement error: both `before_symbol_id` and `after_symbol_id` set, or
    /// the anchor is not a live member of the target container at `tx.base + staged`.
    #[error("invalid placement: {0}")]
    InvalidPlacement(String),
    /// `commit` of a transaction with no staged writes, container ops or order changes
    /// (`HEAD` is left unchanged and the transaction stays open).
    #[error(
        "transaction {0} has no staged changes: nothing to commit (stage a write or abort the transaction)"
    )]
    EmptyTransaction(TxId),
    /// [`CommitEngine::delete_ref`] of the protected default ref ([`PROTECTED_REF`]).
    #[error("refusing to delete protected ref `{0}`")]
    ProtectedRef(RefName),
    /// [`CommitEngine::delete_ref`] of a ref that open transactions still target.
    #[error(
        "ref `{ref_name}` has open transaction(s) {tx_ids:?} (conflict): commit or abort them before deleting it"
    )]
    RefInUse {
        ref_name: RefName,
        tx_ids: Vec<TxId>,
    },
}

/// The protected default ref: [`CommitEngine::delete_ref`] never removes it (`mainExists`,
/// `models/gc.qnt` / `proofs/SACE/GC.lean`).
pub const PROTECTED_REF: &str = "main";

/// Report returned by interactive `rebase_tx` (§4.2, §5.3).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RebaseReport {
    pub tx_id: TxId,
    pub new_base_commit: CommitId,
    pub new_base_snapshot: String,
    /// Always empty on success since issue #63: a symbol this tx wrote that was concurrently
    /// modified on `HEAD` fails `rebase_tx` closed with `CommitError::WriteConflict` (the tx is
    /// left untouched), and rank-only re-ranks carry `HEAD`'s record forward instead. Kept for
    /// wire compatibility.
    pub conflicting_symbols: Vec<SymbolId>,
    /// Advisory diagnostics for all staged writes checked against the new base snapshot.
    pub advisory_diagnostics: Vec<Diagnostic>,
    /// Containers this tx creates / edits / deletes whose metadata (or existence) changed on
    /// `HEAD` in a way the rebase could NOT reconcile (kept staged; `commit` rejects them with
    /// `ContainerConflict` until the agent re-stages or aborts).
    #[serde(default)]
    pub conflicting_containers: Vec<ContainerId>,
    /// Containers whose concurrent `external_imports` edit on `HEAD` was 3-way merged with this
    /// tx's staged imports edit (both agents' additions and removals survive).
    #[serde(default)]
    pub merged_containers: Vec<ContainerId>,
}

/// Handle-only open transaction (`proofs/SACE/Memory.lean` `ram_strictly_bounded`):
/// Stores ONLY `base_snapshot_id` (hash) + staged `writes` (O(k) RAM — NEVER clones the
/// full repository `Snapshot` per open transaction!).
///
/// Serializable so a host can persist every acknowledged staged state and re-open the tx after a
/// crash ([`CommitEngine::hydrate_tx`]; Model 20 `invAckedStageDurable`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TxHandle {
    pub tx_id: TxId,
    pub agent_id: AgentId,
    pub target_ref: RefName,
    pub base_commit: CommitId,
    pub base_snapshot_id: String,
    pub writes: BTreeMap<SymbolId, SymbolVersion>,
    pub order_touched: BTreeSet<ContainerId>,
    /// Explicit `contract_surface` overrides, re-applied whenever a staged write is re-analysed.
    pub contract_overrides: BTreeMap<SymbolId, Contract>,
    /// New or updated containers (`create_container`, `update_container_imports`). Only their
    /// non-member metadata is authoritative: `members` are always reconciled against the
    /// snapshot the tx is applied to, so a sibling created concurrently on `HEAD` is never lost.
    pub container_writes: BTreeMap<ContainerId, Container>,
    /// Tombstoned container deletions (`delete_container`).
    pub deleted_containers: BTreeSet<ContainerId>,
    /// For every container in `container_writes ∪ deleted_containers`: the container record each
    /// op was staged against (`None` = did not exist, i.e. a create). Phase 2 rejects the tx with
    /// `ContainerConflict` when `HEAD`'s non-member metadata differs from it; `rebase_tx` only
    /// advances it for changes it reconciled (so an unmerged concurrent change is never lost).
    pub container_bases: BTreeMap<ContainerId, Option<Container>>,
    /// Unresolved-edge ratchet this tx commits under (stamped by `begin_tx` from the engine's
    /// [`CommitEngine::unresolved_ratchet`], so every commit path, pooled or not, enforces it).
    pub unresolved_ratchet: UnresolvedRatchet,
}

impl TxHandle {
    /// Borrowed view of this tx's container operations.
    pub fn container_ops(&self) -> ContainerOps<'_> {
        ContainerOps {
            writes: &self.container_writes,
            deleted: &self.deleted_containers,
        }
    }

    /// Total staged items (symbol writes + container writes + container deletes).
    pub fn staged_len(&self) -> usize {
        self.writes.len() + self.container_writes.len() + self.deleted_containers.len()
    }
}

/// Borrowed container operations of a transaction (see [`apply_overlay_full`]).
#[derive(Debug, Clone, Copy)]
pub struct ContainerOps<'a> {
    pub writes: &'a BTreeMap<ContainerId, Container>,
    pub deleted: &'a BTreeSet<ContainerId>,
}

impl ContainerOps<'_> {
    /// No container operations (what plain [`apply_overlay`] applies).
    pub fn none() -> ContainerOps<'static> {
        static EMPTY_W: BTreeMap<ContainerId, Container> = BTreeMap::new();
        static EMPTY_D: BTreeSet<ContainerId> = BTreeSet::new();
        ContainerOps {
            writes: &EMPTY_W,
            deleted: &EMPTY_D,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.writes.is_empty() && self.deleted.is_empty()
    }

    /// Every container id this tx creates, edits or deletes.
    pub fn touched(&self) -> BTreeSet<ContainerId> {
        self.writes
            .keys()
            .chain(self.deleted.iter())
            .cloned()
            .collect()
    }
}

/// Result of Phase 1 scoped validation against a specific `check_snapshot`.
#[derive(Debug, Clone)]
pub struct CheckedTx {
    pub check_snapshot: Snapshot,
    pub derived_writes: BTreeMap<SymbolId, SymbolVersion>,
    pub checked_set: BTreeSet<SymbolId>,
    pub overlay: Snapshot,
}

/// Apply `writes ∪ derived_writes` and bump `order_ver` on `order_touched` containers.
pub fn apply_overlay(
    base: &Snapshot,
    writes: &BTreeMap<SymbolId, SymbolVersion>,
    derived_writes: &BTreeMap<SymbolId, SymbolVersion>,
    order_touched: &BTreeSet<ContainerId>,
    new_ver: u64,
    commit_id_stamp: Option<&str>,
) -> Snapshot {
    let mut syms = base.symbols.clone();
    for (id, sv) in derived_writes {
        let mut copy = sv.clone();
        copy.sym_ver = new_ver;
        if let Some(cid) = commit_id_stamp {
            copy.body_commit = cid.to_string();
            copy.last_commit = cid.to_string();
        }
        copy.rehash();
        syms.insert(id.clone(), copy);
    }
    for (id, sv) in writes {
        let mut copy = sv.clone();
        copy.sym_ver = new_ver;
        if let Some(cid) = commit_id_stamp {
            let prev = base.symbols.get(id);
            // Layout (`order_rank`) is NOT body content (issue #280): a rank-only re-write keeps
            // its body lineage, so a concurrent insertion above it never forks the lineage.
            let body_changed =
                prev.is_none_or(|p| p.body_hash != copy.body_hash || p.contract != copy.contract);
            let meta_changed = prev.is_none_or(|p| {
                p.display_name != copy.display_name
                    || p.namespace != copy.namespace
                    || p.container_id != copy.container_id
                    || p.parent_id != copy.parent_id
                    || p.alive != copy.alive
                    || p.visibility != copy.visibility
            });
            if body_changed {
                copy.body_commit = cid.to_string();
            }
            if meta_changed {
                copy.meta_commit = cid.to_string();
            }
            copy.last_commit = cid.to_string();
        }
        copy.rehash();
        syms.insert(id.clone(), copy);
    }

    let mut ctrs = base.containers.clone();
    for cid in order_touched {
        if let Some(ctr) = ctrs.get_mut(cid) {
            ctr.order_ver = new_ver;
            ctr.rehash();
        }
    }

    Snapshot::from_maps(syms, ctrs)
}

/// [`apply_overlay`] plus the tx's container operations: `ops.writes` (created / updated
/// containers, keeping the target snapshot's `members` + `order_ver`), `ops.deleted` (removed),
/// and commutative `members` reconciliation for every created, tombstoned or moved symbol
/// (see [`reconcile_members`]). With `ContainerOps::none()` and no membership change this is
/// byte-identical to [`apply_overlay`].
pub fn apply_overlay_full(
    base: &Snapshot,
    writes: &BTreeMap<SymbolId, SymbolVersion>,
    derived_writes: &BTreeMap<SymbolId, SymbolVersion>,
    ops: ContainerOps<'_>,
    order_touched: &BTreeSet<ContainerId>,
    new_ver: u64,
    commit_id_stamp: Option<&str>,
) -> Snapshot {
    CommitEngine::overlay(
        base,
        writes,
        derived_writes,
        ops,
        order_touched,
        new_ver,
        commit_id_stamp,
    )
}

/// Apply `ops` to a container map: each staged container's non-member metadata over the current
/// container's `members` / `order_ver` (so concurrent member changes on `HEAD` survive), new
/// containers inserted (`order_ver = new_ver` when order-touched), then deletions removed.
fn apply_container_writes(
    ctrs: &mut BTreeMap<ContainerId, Container>,
    ops: ContainerOps<'_>,
    order_touched: &BTreeSet<ContainerId>,
    new_ver: u64,
) {
    for (cid, staged) in ops.writes {
        let mut next = staged.clone();
        match ctrs.get(cid) {
            Some(cur) => {
                next.members.clone_from(&cur.members);
                next.order_ver = cur.order_ver;
            }
            None if order_touched.contains(cid) => next.order_ver = new_ver,
            None => {}
        }
        next.rehash();
        ctrs.insert(cid.clone(), next);
    }
    for cid in ops.deleted {
        ctrs.remove(cid);
    }
}

/// Commutative `container.members` maintenance shared by the full-snapshot and O(k) delta commit
/// paths. Only symbols whose LIVE membership changes between `prev` (their version in the snapshot
/// being written onto) and `changed` (their new version) are touched: created, resurrected or
/// moved-in symbols are appended to their container in `(order_rank, symbol_id)` order; tombstoned
/// or moved-out symbols are removed. Every other member keeps its position, so two transactions
/// creating siblings in one container commute (neither loses the other's member).
///
/// Placed creates (`create_symbol` with `before_symbol_id` / `after_symbol_id`) also re-rank the
/// siblings that follow the new symbol. An added symbol is therefore inserted right before the
/// first member that `changed` re-ranked (live in the same container in `prev` and `changed`, with
/// a different `order_rank`) and that sorts after it by `(order_rank, symbol_id)`; with no such
/// member it is appended as before. The rule reads only `prev` and `changed`, so the full-snapshot
/// and delta paths produce identical `members`, and plain appends are unchanged.
///
/// Returns the ids of the containers whose `members` changed (already rehashed).
pub fn reconcile_members<'a>(
    ctrs: &mut BTreeMap<ContainerId, Container>,
    prev: &BTreeMap<SymbolId, SymbolVersion>,
    changed: impl IntoIterator<Item = &'a SymbolVersion>,
) -> BTreeSet<ContainerId> {
    let mut removals: BTreeMap<ContainerId, BTreeSet<SymbolId>> = BTreeMap::new();
    let mut additions: BTreeMap<ContainerId, BTreeSet<(u64, SymbolId)>> = BTreeMap::new();
    let mut reranked: BTreeMap<ContainerId, BTreeMap<SymbolId, u64>> = BTreeMap::new();
    for sv in changed {
        let was = prev
            .get(&sv.symbol_id)
            .filter(|p| p.alive)
            .map(|p| &p.container_id);
        let now = sv.alive.then_some(&sv.container_id);
        if was == now {
            let rank_changed = prev
                .get(&sv.symbol_id)
                .is_some_and(|p| p.order_rank != sv.order_rank);
            if sv.alive && rank_changed {
                reranked
                    .entry(sv.container_id.clone())
                    .or_default()
                    .insert(sv.symbol_id.clone(), sv.order_rank);
            }
            continue;
        }
        if let Some(c) = was {
            removals
                .entry(c.clone())
                .or_default()
                .insert(sv.symbol_id.clone());
        }
        if let Some(c) = now {
            additions
                .entry(c.clone())
                .or_default()
                .insert((sv.order_rank, sv.symbol_id.clone()));
        }
    }
    let ids: BTreeSet<ContainerId> = removals.keys().chain(additions.keys()).cloned().collect();
    let mut touched = BTreeSet::new();
    for cid in ids {
        let Some(ctr) = ctrs.get_mut(&cid) else {
            continue;
        };
        let before = ctr.members.clone();
        if let Some(rm) = removals.get(&cid) {
            ctr.members.retain(|m| !rm.contains(m));
        }
        if let Some(add) = additions.get(&cid) {
            let present: BTreeSet<SymbolId> = ctr.members.iter().cloned().collect();
            let ranks = reranked.get(&cid);
            for (rank, sid) in add {
                if present.contains(sid) {
                    continue;
                }
                let slot = ranks.and_then(|r| {
                    ctr.members
                        .iter()
                        .position(|m| r.get(m).is_some_and(|mr| (*mr, m) > (*rank, sid)))
                });
                match slot {
                    Some(i) => ctr.members.insert(i, sid.clone()),
                    None => ctr.members.push(sid.clone()),
                }
            }
        }
        if ctr.members != before {
            ctr.rehash();
            touched.insert(cid);
        }
    }
    touched
}

/// Reject container paths that could escape or confuse a working tree: empty, absolute (`/x`,
/// `\x`, `C:`), `..` traversal, empty / `.` segments, or NUL bytes.
pub fn validate_container_path(path: &str) -> Result<(), CommitError> {
    let bad = |why: &str| Err(CommitError::InvalidPath(format!("`{path}`: {why}")));
    if path.trim().is_empty() {
        return bad("empty path");
    }
    if path.contains('\0') {
        return bad("NUL byte");
    }
    if path.starts_with('/') || path.starts_with('\\') || path.as_bytes().get(1) == Some(&b':') {
        return bad("absolute path");
    }
    for seg in path.split(['/', '\\']) {
        if seg == ".." {
            return bad("`..` traversal");
        }
        if seg.is_empty() || seg == "." {
            return bad("empty or `.` path segment");
        }
    }
    Ok(())
}

/// Container metadata that a concurrent writer may NOT change under a tx that creates, edits or
/// deletes the same container: everything except `members` / `order_ver` / `container_hash`
/// (another agent merely creating a sibling symbol in it is not a conflict), plus existence.
pub fn same_container_meta(a: Option<&Container>, b: Option<&Container>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(a), Some(b)) => {
            a.path_meta == b.path_meta
                && a.language == b.language
                && a.kind == b.kind
                && a.external_imports == b.external_imports
                && a.dep_order == b.dep_order
                && a.ordering_sensitive == b.ordering_sensitive
        }
        _ => false,
    }
}

/// Identifier-like tokens of `text` (`[A-Za-z0-9_$]+`), language-agnostic.
fn identifier_tokens(text: &str) -> BTreeSet<&str> {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
        .filter(|t| !t.is_empty())
        .collect()
}

/// Every identifier an import / header line may bind, and whether any line is a wildcard or
/// glob import (`*`, Go dot-import) that may bind names it does not spell out.
fn import_line_names(lines: &[String]) -> (BTreeSet<&str>, bool) {
    let wildcard = lines.iter().any(|l| {
        let t = l.trim_start();
        l.contains('*') || t.starts_with("import . ") || t.starts_with("import .\"")
    });
    let names = lines.iter().flat_map(|l| identifier_tokens(l)).collect();
    (names, wildcard)
}

/// Containers an added / removed import line can newly bind a member of `members` to, which the
/// dependency closure (existing edges + `dep_order`) does not reach yet:
/// - every container defining a live symbol named by a line token the members mention;
/// - for a wildcard / glob line (whose bound names are not spelled out), every container whose
///   file stem or parent directory is one of the line's tokens (the imported module).
///
/// An over-approximation only widens the analysis slice; it never drops an input.
fn import_target_seeds<'a>(
    store: &dyn ObjectStore,
    snapshot_id: &str,
    names: &BTreeSet<&str>,
    wildcard: bool,
    members: impl Iterator<Item = &'a SymbolVersion>,
) -> Result<BTreeSet<ContainerId>, CommitError> {
    let mut mentioned: BTreeSet<String> = BTreeSet::new();
    for sv in members {
        mentioned.extend(
            identifier_tokens(&sv.body)
                .into_iter()
                .filter(|token| names.contains(token))
                .map(str::to_string),
        );
    }
    let mut seeds: BTreeSet<ContainerId> = store
        .symbols_named_in_snapshot(snapshot_id, &mentioned)?
        .into_values()
        .map(|sv| sv.container_id)
        .collect();
    if wildcard {
        for path in store.container_paths_in_snapshot(snapshot_id)? {
            let mut segments = path.rsplit('/');
            let stem = segments
                .next()
                .and_then(|file| file.split('.').next())
                .unwrap_or_default();
            let parent = segments.next().unwrap_or_default();
            if (names.contains(stem) || names.contains(parent))
                && let Some(cid) = store.find_container_by_path_in_snapshot(snapshot_id, &path)?
            {
                seeds.insert(cid);
            }
        }
    }
    Ok(seeds)
}

/// `c` with `external_imports` replaced (rehashed).
fn with_imports(c: &Container, imports: &[String]) -> Container {
    let mut next = c.clone();
    next.external_imports = imports.to_vec();
    next.rehash();
    next
}

/// Deterministic 3-way merge of two concurrent edits of one `external_imports` list: `theirs`
/// (HEAD) order is kept, lines `ours` removed relative to `base` are dropped, and lines `ours`
/// added are appended in `ours` order. Commutes with the symmetric merge on set contents.
pub fn merge_imports(base: &[String], ours: &[String], theirs: &[String]) -> Vec<String> {
    let removed: BTreeSet<&String> = base.iter().filter(|l| !ours.contains(l)).collect();
    let mut out: Vec<String> = theirs
        .iter()
        .filter(|l| !removed.contains(l))
        .cloned()
        .collect();
    for line in ours {
        if !base.contains(line) && !out.contains(line) {
            out.push(line.clone());
        }
    }
    out
}

/// Read-only view of one snapshot used by the Phase 2 container guards, so the full-snapshot
/// (`MemoryStore`) and O(k) indexed (`SqliteStore`) commit paths share one implementation.
trait SnapView {
    fn container(&self, cid: &str) -> Result<Option<Container>, CommitError>;
    fn live_members(&self, cid: &str) -> Result<Vec<SymbolVersion>, CommitError>;
    fn container_by_path(&self, path: &str) -> Result<Option<ContainerId>, CommitError>;
}

struct FullView<'a>(&'a Snapshot);

impl SnapView for FullView<'_> {
    fn container(&self, cid: &str) -> Result<Option<Container>, CommitError> {
        Ok(self.0.containers.get(cid).cloned())
    }
    fn live_members(&self, cid: &str) -> Result<Vec<SymbolVersion>, CommitError> {
        Ok(self
            .0
            .live_symbols()
            .filter(|(_, sv)| sv.container_id == cid)
            .map(|(_, sv)| sv.clone())
            .collect())
    }
    fn container_by_path(&self, path: &str) -> Result<Option<ContainerId>, CommitError> {
        Ok(self
            .0
            .containers
            .values()
            .find(|c| c.path_meta == path)
            .map(|c| c.container_id.clone()))
    }
}

struct StoreView<'a> {
    store: &'a dyn ObjectStore,
    snapshot_id: &'a str,
}

impl SnapView for StoreView<'_> {
    fn container(&self, cid: &str) -> Result<Option<Container>, CommitError> {
        let mut ids = BTreeSet::new();
        ids.insert(cid.to_string());
        Ok(self
            .store
            .get_containers_in_snapshot(self.snapshot_id, &ids)?
            .remove(cid))
    }
    fn live_members(&self, cid: &str) -> Result<Vec<SymbolVersion>, CommitError> {
        Ok(self
            .store
            .container_members_in_snapshot(self.snapshot_id, cid)?)
    }
    fn container_by_path(&self, path: &str) -> Result<Option<ContainerId>, CommitError> {
        Ok(self
            .store
            .find_container_by_path_in_snapshot(self.snapshot_id, path)?)
    }
}

/// Phase 2 container guards (inside the retry loop of both commit paths, so a CAS retry
/// re-evaluates them against the new `HEAD`):
/// 1. Container write & path collision: every container `tx` creates / edits / deletes must have
///    the same non-member metadata (and existence) at `HEAD` as at `tx.base`, and a created
///    container's `path_meta` must not be owned by another live container at `HEAD`.
/// 2. Live container: every live symbol `tx` writes must target a container that exists at
///    `HEAD + tx` (concurrently deleted -> `ContainerConflict`, never existed -> `ContainerNotFound`).
/// 3. Non-empty delete: a deleted container must have zero live symbols at `HEAD + tx`.
fn container_guards(
    tx: &TxHandle,
    base: &dyn SnapView,
    head: &dyn SnapView,
) -> Result<(), CommitError> {
    let ops = tx.container_ops();
    let mut conflicts = Vec::new();
    for cid in ops.touched() {
        let base_c = match tx.container_bases.get(&cid) {
            Some(expected) => expected.clone(),
            None => base.container(&cid)?,
        };
        let head_c = head.container(&cid)?;
        if !same_container_meta(base_c.as_ref(), head_c.as_ref()) {
            conflicts.push(cid.clone());
            continue;
        }
        if base_c.is_none()
            && let Some(created) = ops.writes.get(&cid)
            && let Some(owner) = head.container_by_path(&created.path_meta)?
            && owner != cid
            && !ops.deleted.contains(&owner)
        {
            conflicts.push(cid.clone());
        }
    }
    if !conflicts.is_empty() {
        return Err(CommitError::ContainerConflict(conflicts));
    }

    let mut checked: BTreeSet<&ContainerId> = BTreeSet::new();
    for sv in tx.writes.values().filter(|sv| sv.alive) {
        let cid = &sv.container_id;
        if !checked.insert(cid) || ops.writes.contains_key(cid) {
            continue;
        }
        if ops.deleted.contains(cid) || head.container(cid)?.is_none() {
            return Err(if base.container(cid)?.is_some() {
                CommitError::ContainerConflict(vec![cid.clone()])
            } else {
                CommitError::ContainerNotFound(cid.clone())
            });
        }
    }

    for cid in ops.deleted {
        let mut live: BTreeSet<SymbolId> = head
            .live_members(cid)?
            .into_iter()
            .filter(|sv| !tx.writes.contains_key(&sv.symbol_id))
            .map(|sv| sv.symbol_id)
            .collect();
        for (sid, sv) in &tx.writes {
            if sv.alive && &sv.container_id == cid {
                live.insert(sid.clone());
            }
        }
        if !live.is_empty() {
            return Err(CommitError::ContainerNotEmpty {
                container_id: cid.clone(),
                live_symbols: live.into_iter().collect(),
            });
        }
    }
    Ok(())
}

/// Whether a staged write must be (re-)analysed: it is live and its body, refs, contract or doc
/// differ from its version at the base (or it is new). A doc-only difference re-analyses too, so an
/// edit-then-revert of a doc comment within one tx never keeps the edited `doc`. Renames, moves and deletes of an untouched body skip.
fn needs_analysis(sv: &SymbolVersion, base: Option<&SymbolVersion>) -> bool {
    sv.alive
        && base.is_none_or(|b| {
            b.body != sv.body
                || b.language != sv.language
                || b.refs != sv.refs
                || b.contract != sv.contract
                || b.doc != sv.doc
        })
}

/// The version of a staged write handed to the adapter for analysis: its refs are widened with the
/// base version's refs, so every name its container imported at the base stays bound in the
/// projected overlay (e.g. a call dropped and then restored within one tx). The extracted refs
/// come solely from the body, so the widening never leaks into the result.
fn analysis_probe(sv: &SymbolVersion, base: Option<&SymbolVersion>) -> SymbolVersion {
    let mut probe = sv.clone();
    if let Some(b) = base {
        probe.refs.extend(b.refs.iter().cloned());
    }
    probe
}

/// Containers holding the contract peers of `syms` (see
/// [`LanguageAdapter::analysis_seed_patterns`]): resolved through the store's body grep so a
/// brand-new cross-language consumer's producer (which no stored edge leads to yet) is part of
/// the closure slice it is analysed and validated against. Seeds only; never `order_touched`.
fn contract_peer_seeds<'a>(
    store: &dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    snapshot_id: &str,
    syms: impl IntoIterator<Item = &'a SymbolVersion>,
) -> Result<BTreeSet<ContainerId>, StoreError> {
    let patterns = peer_patterns(adapter, syms);
    let mut out = BTreeSet::new();
    for pattern in patterns {
        // No truncating limit: a prefix-sharing contract name must never crowd out the producer.
        for hit in store.grep_in_snapshot(snapshot_id, &pattern, usize::MAX)? {
            out.insert(hit.container_id);
        }
    }
    Ok(out)
}

/// First-parent hops [`disk_drift_seeds`] walks from `HEAD` back to the import root (matches
/// `SqliteStore`'s `changed_containers_between` delta-step bound: a longer history is unbounded
/// there anyway).
const MAX_DRIFT_HOPS: usize = 256;

/// At most this many drifted containers join a validation slice; beyond it the drift set is
/// dropped (pre-drift behaviour) rather than turning every `O(k)` slice into a bulk load.
const MAX_DRIFT_SEEDS: usize = 1024;

/// Containers where `target_ref`'s `HEAD` may differ from the on-disk checkout a language adapter
/// mirrors its UNPROJECTED files from: every container changed since the ref's root (import)
/// commit, via `ObjectStore::changed_containers_between` (`O(k)` on `SqliteStore`).
///
/// Why: a closure slice projects only the tx's containers and their dependency closure, and the
/// adapter fills in every other file from disk. A sibling module committed to `main` but never
/// exported (a new `pub mod extra;` and its `extra.rs`, a caller in another file, a deleted
/// file's parent `mod` line) would then be type-checked against its stale on-disk copy, and a
/// valid commit rejected (or a broken one accepted). Seeding every drifted container makes the
/// projected slice agree with `HEAD` wherever `HEAD` differs from the imported checkout.
///
/// `HEAD` (not the checked snapshot) is the target: the walk unions every delta layer back to
/// the root, so it is a superset for any snapshot on the ref (ids absent there are skipped by the
/// closure walk), and `SqliteStore` answers only for a synced head. Best effort and never an
/// error: stores without delta commits (whose closure slice is the whole snapshot), histories
/// past [`MAX_DRIFT_HOPS`], a store that cannot bound the set (e.g. a container path change, or
/// a `gc_sweep` that compacted `HEAD` into a standalone base) and sets above [`MAX_DRIFT_SEEDS`]
/// all yield no extra seeds.
fn disk_drift_seeds(store: &dyn ObjectStore, target_ref: &str) -> BTreeSet<ContainerId> {
    if !store.supports_delta_commit() {
        return BTreeSet::new();
    }
    let Ok(head_cid) = store.get_ref(target_ref) else {
        return BTreeSet::new();
    };
    let Ok(head) = store.get_commit(&head_cid) else {
        return BTreeSet::new();
    };
    let mut root_snapshot = None;
    let mut cur = head.clone();
    for _ in 0..=MAX_DRIFT_HOPS {
        // `sync_from_git` writes a standalone snapshot that matches the on-disk checkout, so
        // disk drift since the last sync starts here rather than at the original import root.
        if cur.agent_id.starts_with("git-sync:") {
            root_snapshot = Some(cur.snapshot_id);
            break;
        }
        match cur.parents.first() {
            None => {
                root_snapshot = Some(cur.snapshot_id);
                break;
            }
            Some(parent) => match store.get_commit(parent) {
                Ok(c) => cur = c,
                Err(_) => break,
            },
        }
    }
    let Some(root_snapshot) = root_snapshot else {
        return BTreeSet::new();
    };
    match store.changed_containers_between(&root_snapshot, &head.snapshot_id) {
        Ok(Some(drift)) if drift.len() <= MAX_DRIFT_SEEDS => drift,
        _ => BTreeSet::new(),
    }
}

/// Body patterns locating the contract peers of every live symbol in `syms`.
fn peer_patterns<'a>(
    adapter: &dyn LanguageAdapter,
    syms: impl IntoIterator<Item = &'a SymbolVersion>,
) -> BTreeSet<String> {
    let mut patterns = BTreeSet::new();
    for sv in syms {
        if sv.alive {
            patterns.extend(adapter.analysis_seed_patterns(sv));
        }
    }
    patterns
}

/// `symbol_id -> sym_ver` of every live contract peer (store hit of `patterns`) in `snapshot_id`,
/// excluding `exclude`. Phase 2 guard (f): a peer created, deleted or edited between the check
/// snapshot and HEAD (e.g. a concurrent second producer of the same contract name, which shares
/// no edge with this tx) makes the tx stale.
fn store_peer_versions(
    store: &dyn ObjectStore,
    snapshot_id: &str,
    patterns: &BTreeSet<String>,
    exclude: &BTreeSet<SymbolId>,
) -> Result<BTreeMap<SymbolId, u64>, StoreError> {
    let mut out = BTreeMap::new();
    for pattern in patterns {
        for hit in store.grep_in_snapshot(snapshot_id, pattern, usize::MAX)? {
            if !exclude.contains(&hit.symbol_id) {
                out.insert(hit.symbol_id, hit.sym_ver);
            }
        }
    }
    Ok(out)
}

/// [`store_peer_versions`] over an in-memory snapshot (the full-snapshot commit path).
fn snapshot_peer_versions(
    snapshot: &Snapshot,
    patterns: &BTreeSet<String>,
    exclude: &BTreeSet<&SymbolId>,
) -> BTreeMap<SymbolId, u64> {
    snapshot
        .live_symbols()
        .filter(|(id, sv)| {
            !exclude.contains(id) && patterns.iter().any(|p| sv.body.contains(p.as_str()))
        })
        .map(|(id, sv)| (id.clone(), sv.sym_ver))
        .collect()
}

/// Re-extract `refs` + `contract` (+ `doc`, when the adapter reports it) of one staged write
/// against `overlay` (fail closed).
///
/// The fresh `doc` is applied BEFORE the contract override is finalized and before `rehash()`, so
/// `version_hash`, the cross-language directive scan and the BM25 doc column all see the doc
/// comment the new body actually carries (a removed doc comment clears it).
fn analyze_one(
    adapter: &dyn LanguageAdapter,
    overlay: &Snapshot,
    sv: &SymbolVersion,
    contract_override: Option<&Contract>,
) -> Result<SymbolVersion, CommitError> {
    let analysis = adapter
        .analyze_symbol_with_doc(overlay, sv)
        .map_err(|message| CommitError::AnalysisFailed {
            symbol_id: sv.symbol_id.clone(),
            message,
        })?;
    let mut next = sv.clone();
    next.refs = analysis.refs;
    if let Some(doc) = analysis.doc {
        next.doc = doc;
    }
    // An explicit override replaces the adapter's contract, but the adapter still finalizes it
    // (e.g. the polyglot router re-attaches the cross-language schema the face must carry).
    next.contract = match contract_override {
        Some(c) => adapter.finalize_contract(&next, c),
        None => analysis.contract,
    };
    next.rehash();
    Ok(next)
}

/// Re-analyse every staged write that needs it against `base + writes + ops`, so edges and
/// contracts reflect the bindings in force NOW (a later write in the tx, e.g. `move_symbol`, a
/// created container, or a rebase can change what a name in an earlier-staged body resolves to).
fn reanalyze_writes(
    adapter: &dyn LanguageAdapter,
    base: &Snapshot,
    writes: &BTreeMap<SymbolId, SymbolVersion>,
    ops: ContainerOps<'_>,
    order_touched: &BTreeSet<ContainerId>,
    overrides: &BTreeMap<SymbolId, Contract>,
) -> Result<BTreeMap<SymbolId, SymbolVersion>, CommitError> {
    if !writes
        .values()
        .any(|sv| needs_analysis(sv, base.symbols.get(&sv.symbol_id)))
    {
        return Ok(writes.clone());
    }
    let probes: BTreeMap<SymbolId, SymbolVersion> = writes
        .iter()
        .map(|(sid, sv)| {
            let base_sv = base.symbols.get(sid);
            let p = if needs_analysis(sv, base_sv) {
                analysis_probe(sv, base_sv)
            } else {
                sv.clone()
            };
            (sid.clone(), p)
        })
        .collect();
    let overlay =
        CommitEngine::overlay(base, &probes, &BTreeMap::new(), ops, order_touched, 0, None);
    let mut out = writes.clone();
    for (sid, sv) in writes {
        if needs_analysis(sv, base.symbols.get(sid)) {
            out.insert(
                sid.clone(),
                analyze_one(adapter, &overlay, &probes[sid], overrides.get(sid))?,
            );
        }
    }
    Ok(out)
}

/// Core commit engine coordinating handle-only transactions against an `ObjectStore`.
#[derive(Debug)]
pub struct CommitEngine {
    /// Caller-supplied namespace that makes GC pin keys unique ACROSS processes sharing one
    /// store (e.g. `sace-mcp` passes its pid). The engine never reads OS state itself.
    pin_namespace: String,
    instance_id: u64,
    /// Optional deterministic pin prefix (`tx:<prefix>:<tx_id>`) for hosts whose `tx_id`
    /// sequence is crash-durable and globally unique per store (e.g. `sace-server`): pins
    /// created before a crash are cleanly overwritten on [`Self::hydrate_tx`] and released
    /// when the tx later commits, aborts, or expires, avoiding leaked cross-restart pins.
    stable_pin_prefix: Option<String>,
    next_tx_id: TxId,
    max_retries: u32,
    max_staged_per_tx: usize,
    txs: BTreeMap<TxId, TxHandle>,
    policy: sace_model::RepoPolicy,
    test_classifier: crate::policy::TestClassifier,
    caller_policy_scope: sace_model::CallerPolicyScope,
    /// Unresolved-edge ratchet stamped on every new tx (default [`UnresolvedRatchet::Off`]).
    unresolved_ratchet: UnresolvedRatchet,
}

static NEXT_ENGINE_INSTANCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

impl CommitEngine {
    pub fn new(max_retries: u32) -> Self {
        Self::with_limits(max_retries, 1024)
    }

    pub fn with_limits(max_retries: u32, max_staged_per_tx: usize) -> Self {
        Self {
            pin_namespace: String::from("local"),
            instance_id: NEXT_ENGINE_INSTANCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
            stable_pin_prefix: None,
            next_tx_id: 1,
            max_retries,
            max_staged_per_tx,
            txs: BTreeMap::new(),
            policy: sace_model::RepoPolicy::default(),
            test_classifier: crate::policy::no_test_classification,
            caller_policy_scope: sace_model::CallerPolicyScope::unrestricted_admin(),
            unresolved_ratchet: UnresolvedRatchet::Off,
        }
    }

    /// The application-owned test recognition of the edit policy.
    #[must_use]
    pub fn test_classifier(&self) -> crate::policy::TestClassifier {
        self.test_classifier
    }

    /// Supply application-owned test recognition for the edit policy.
    #[must_use]
    pub fn with_test_classifier(mut self, classifier: crate::policy::TestClassifier) -> Self {
        self.test_classifier = classifier;
        self
    }

    /// Sets the repository policy for subsequent stages and commits.
    pub fn set_policy(&mut self, policy: sace_model::RepoPolicy) {
        self.policy = policy;
    }

    /// Sets the repository policy before sharing this engine with callers.
    #[must_use]
    pub fn with_policy(mut self, policy: sace_model::RepoPolicy) -> Self {
        self.set_policy(policy);
        self
    }

    /// Supplies the authenticated scope for the current write request.
    pub fn set_caller_policy_scope(&mut self, caller: sace_model::CallerPolicyScope) {
        self.caller_policy_scope = caller;
    }

    /// Returns the trusted scope in effect for the current request.
    #[must_use]
    pub fn caller_policy_scope(&self) -> &sace_model::CallerPolicyScope {
        &self.caller_policy_scope
    }

    /// Checks a known path before planning a structural operation.
    ///
    /// # Errors
    /// Returns a denial if the caller cannot write to the path.
    pub fn check_path_policy(&self, path: &str) -> Result<(), CommitError> {
        crate::policy::check_path(&self.policy, &self.caller_policy_scope, path)
    }

    /// Checks an open transaction using the target ref's current snapshot.
    ///
    /// # Errors
    /// Returns a policy denial or a store error.
    pub fn check_commit_policy(
        store: &dyn ObjectStore,
        tx: &TxHandle,
        policy: &sace_model::RepoPolicy,
        caller: &sace_model::CallerPolicyScope,
    ) -> Result<(), CommitError> {
        let head = store.get_ref(&tx.target_ref)?;
        let snapshot_id = store.get_commit(&head)?.snapshot_id;
        Self::check_commit_policy_with_derived(
            store,
            tx,
            &snapshot_id,
            &BTreeMap::new(),
            policy,
            caller,
            crate::policy::no_test_classification,
        )
    }

    /// Checks explicit and derived writes against the snapshot a commit would replace.
    ///
    /// # Errors
    /// Returns a policy denial or a store error.
    pub fn check_commit_policy_with_derived(
        store: &dyn ObjectStore,
        tx: &TxHandle,
        head_snapshot_id: &str,
        derived: &BTreeMap<SymbolId, SymbolVersion>,
        policy: &sace_model::RepoPolicy,
        caller: &sace_model::CallerPolicyScope,
        classify: crate::policy::TestClassifier,
    ) -> Result<(), CommitError> {
        Self::check_commit_policy_with_adapter(
            store,
            tx,
            head_snapshot_id,
            derived,
            policy,
            caller,
            classify,
            None,
        )
    }

    /// [`Self::check_commit_policy_with_derived`] that also asks `adapter` for each live write's
    /// [`LanguageAdapter::module_requests`], so `forbid_import` rules cover languages whose
    /// imports are symbols rather than container `external_imports` (#259).
    ///
    /// # Errors
    /// Returns a policy denial or a store error.
    #[expect(
        clippy::too_many_arguments,
        reason = "the commit-policy inputs plus the optional adapter hook; a struct would only rename them"
    )]
    pub fn check_commit_policy_with_adapter(
        store: &dyn ObjectStore,
        tx: &TxHandle,
        head_snapshot_id: &str,
        derived: &BTreeMap<SymbolId, SymbolVersion>,
        policy: &sace_model::RepoPolicy,
        caller: &sace_model::CallerPolicyScope,
        classify: crate::policy::TestClassifier,
        adapter: Option<&dyn LanguageAdapter>,
    ) -> Result<(), CommitError> {
        crate::policy::check_tx(
            store,
            tx,
            head_snapshot_id,
            derived,
            policy,
            caller,
            classify,
            adapter,
        )
    }

    /// Run an existing staging operation and admit the resulting overlay only if policy allows it.
    fn stage_with_policy<T>(
        &mut self,
        store: &dyn ObjectStore,
        adapter: Option<&dyn LanguageAdapter>,
        tx_id: TxId,
        stage: impl FnOnce(&mut Self) -> Result<T, CommitError>,
    ) -> Result<T, CommitError> {
        if !crate::policy::is_active(&self.policy, &self.caller_policy_scope) {
            return stage(self);
        }
        let checkpoint = self.checkpoint_tx(tx_id)?;
        let result = stage(self).and_then(|value| {
            let tx = self.tx(tx_id)?;
            Self::check_commit_policy_with_adapter(
                store,
                tx,
                &tx.base_snapshot_id,
                &BTreeMap::new(),
                &self.policy,
                &self.caller_policy_scope,
                self.test_classifier,
                adapter,
            )?;
            Ok(value)
        });
        if result.is_err() {
            self.restore_tx(checkpoint)?;
        }
        result
    }

    /// Commit every tx begun from now on under `mode` (see [`check_unresolved_ratchet`]).
    #[must_use]
    pub fn with_unresolved_ratchet(mut self, mode: UnresolvedRatchet) -> Self {
        self.unresolved_ratchet = mode;
        self
    }

    /// [`Self::with_unresolved_ratchet`] on a live engine (already open txs keep their mode).
    pub fn set_unresolved_ratchet(&mut self, mode: UnresolvedRatchet) {
        self.unresolved_ratchet = mode;
    }

    pub fn unresolved_ratchet(&self) -> UnresolvedRatchet {
        self.unresolved_ratchet
    }

    /// Namespace GC pin keys (`tx:<namespace>:<instance>:<tx>`). Every process that shares a
    /// persistent store with other processes MUST pass a value unique among them (its pid is
    /// the conventional choice); in-process engines are already disambiguated by `instance_id`.
    pub fn with_pin_namespace(mut self, namespace: impl Into<String>) -> Self {
        self.pin_namespace = namespace.into();
        self
    }

    /// Use a deterministic GC pin prefix (`tx:<prefix>:<tx_id>`) without a per-process or
    /// per-instance discriminator. Safe when the host allocates strictly monotonic, store-unique
    /// `tx_id`s (e.g. `sace-server`'s durable `mcp_tx_seq`), so pins survive restarts under the
    /// same key and are released cleanly on commit, abort, or crash-expiry.
    #[must_use]
    pub fn with_stable_pin_prefix(mut self, prefix: impl Into<String>) -> Self {
        self.stable_pin_prefix = Some(prefix.into());
        self
    }

    /// The GC snapshot pin key used for `tx_id`.
    pub fn tx_pin_key(&self, tx_id: TxId) -> String {
        self.pin_key(tx_id)
    }

    fn pin_key(&self, tx_id: TxId) -> String {
        if let Some(prefix) = &self.stable_pin_prefix {
            format!("tx:{prefix}:{tx_id}")
        } else {
            format!("tx:{}:{}:{tx_id}", self.pin_namespace, self.instance_id)
        }
    }

    pub fn active_tx(&self, tx_id: TxId) -> Option<&TxHandle> {
        self.txs.get(&tx_id)
    }

    pub fn active_tx_count(&self) -> usize {
        self.txs.len()
    }

    pub fn total_staged_writes(&self) -> usize {
        self.txs.values().map(TxHandle::staged_len).sum()
    }

    /// The overlay every engine path validates and commits: [`apply_overlay`] followed by the
    /// container operations and `members` reconciliation (see [`apply_overlay_full`]).
    fn overlay(
        base: &Snapshot,
        writes: &BTreeMap<SymbolId, SymbolVersion>,
        derived_writes: &BTreeMap<SymbolId, SymbolVersion>,
        ops: ContainerOps<'_>,
        order_touched: &BTreeSet<ContainerId>,
        new_ver: u64,
        commit_id_stamp: Option<&str>,
    ) -> Snapshot {
        let mut snap = apply_overlay(
            base,
            writes,
            derived_writes,
            order_touched,
            new_ver,
            commit_id_stamp,
        );
        let mut dirty = !ops.is_empty();
        apply_container_writes(&mut snap.containers, ops, order_touched, new_ver);
        let changed: Vec<&SymbolVersion> = writes
            .keys()
            .chain(derived_writes.keys())
            .filter_map(|sid| snap.symbols.get(sid))
            .collect();
        let touched = reconcile_members(&mut snap.containers, &base.symbols, changed);
        dirty |= !touched.is_empty();
        if dirty {
            snap.compute_id();
        }
        snap
    }

    fn tx(&self, tx_id: TxId) -> Result<&TxHandle, CommitError> {
        self.txs.get(&tx_id).ok_or(CommitError::TxNotFound(tx_id))
    }

    fn check_stage_limit(&self, tx: &TxHandle, extra: usize) -> Result<(), CommitError> {
        if tx.staged_len() + extra > self.max_staged_per_tx {
            return Err(CommitError::StageLimitExceeded {
                tx_id: tx.tx_id,
                limit: self.max_staged_per_tx,
            });
        }
        Ok(())
    }

    /// Container `cid` at `tx.base + staged` (`None` when absent or deleted in this tx).
    fn staged_container(
        store: &dyn ObjectStore,
        tx: &TxHandle,
        cid: &str,
    ) -> Result<Option<Container>, CommitError> {
        if tx.deleted_containers.contains(cid) {
            return Ok(None);
        }
        if let Some(c) = tx.container_writes.get(cid) {
            return Ok(Some(c.clone()));
        }
        StoreView {
            store,
            snapshot_id: &tx.base_snapshot_id,
        }
        .container(cid)
    }

    /// Live symbols of container `cid` at `tx.base + staged writes`.
    fn staged_live_members(
        store: &dyn ObjectStore,
        tx: &TxHandle,
        cid: &str,
    ) -> Result<BTreeMap<SymbolId, SymbolVersion>, CommitError> {
        let mut out: BTreeMap<SymbolId, SymbolVersion> = store
            .container_members_in_snapshot(&tx.base_snapshot_id, cid)?
            .into_iter()
            .filter(|sv| !tx.writes.contains_key(&sv.symbol_id))
            .map(|sv| (sv.symbol_id.clone(), sv))
            .collect();
        for (sid, sv) in &tx.writes {
            if sv.alive && sv.container_id == cid {
                out.insert(sid.clone(), sv.clone());
            }
        }
        Ok(out)
    }

    /// Seed containers of a tx-scoped closure slice: order-touched, container ops, written
    /// symbols' containers, plus `extra`.
    fn tx_seed_containers(tx: &TxHandle, extra: &[&str]) -> BTreeSet<ContainerId> {
        let mut seeds: BTreeSet<ContainerId> = tx.order_touched.clone();
        seeds.extend(tx.container_ops().touched());
        for sv in tx.writes.values() {
            seeds.insert(sv.container_id.clone());
        }
        seeds.extend(extra.iter().map(|s| (*s).to_string()));
        seeds
    }

    fn advisory_base(
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx: &TxHandle,
        mut seeds: BTreeSet<ContainerId>,
        pending: Option<&SymbolVersion>,
    ) -> Result<Snapshot, CommitError> {
        let writes = tx.writes.values().chain(pending);
        let probe = pending.or_else(|| tx.writes.values().next());
        if let Some(sv) = probe
            && let Some(container) = Self::staged_container(store, tx, &sv.container_id)?
            && adapter.local_analysis(sv, &container).is_some()
            && let Some(snapshot) = Self::local_advisory_base(store, adapter, tx, &seeds, pending)?
        {
            return Ok(snapshot);
        }
        seeds.extend(contract_peer_seeds(
            store,
            adapter,
            &tx.base_snapshot_id,
            writes,
        )?);
        seeds.extend(disk_drift_seeds(store, &tx.target_ref));
        Ok(store.get_closure_snapshot(&tx.base_snapshot_id, &seeds)?)
    }

    fn local_advisory_base(
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx: &TxHandle,
        seeds: &BTreeSet<ContainerId>,
        pending: Option<&SymbolVersion>,
    ) -> Result<Option<Snapshot>, CommitError> {
        // Deletion can derive writes in other files. Leave it on the dependency-closure path.
        if !tx.deleted_containers.is_empty()
            || tx.writes.values().chain(pending).any(|sv| !sv.alive)
        {
            return Ok(None);
        }
        let id = &tx.base_snapshot_id;
        let mut base = store.get_container_slice(id, seeds)?;
        if pending.is_none() {
            // Advisory batch validation checks existing callers of changed faces as well.
            let mut callers = BTreeSet::new();
            for (sid, next) in &tx.writes {
                if base
                    .symbols
                    .get(sid)
                    .is_none_or(|old| old.face() != next.face())
                {
                    callers.extend(store.reverse_callers_in_snapshot(id, sid)?);
                }
            }
            let mut caller_containers: BTreeSet<_> = store
                .get_symbols_in_snapshot(id, &callers)?
                .into_values()
                .map(|sv| sv.container_id)
                .collect();
            caller_containers.retain(|cid| !seeds.contains(cid));
            let callers = store.get_container_slice(id, &caller_containers)?;
            base.containers.extend(callers.containers);
            base.symbols.extend(callers.symbols);
        }
        let mut names = BTreeSet::new();
        let mut paths = BTreeSet::new();
        let mut deps = BTreeSet::new();
        for sv in base
            .symbols
            .values()
            .chain(tx.writes.values())
            .chain(pending)
        {
            let c = tx
                .container_writes
                .get(&sv.container_id)
                .or_else(|| base.containers.get(&sv.container_id));
            let Some(inputs) = c.and_then(|c| adapter.local_analysis(sv, c)) else {
                return Ok(None);
            };
            names.extend(inputs.names);
            paths.extend(inputs.paths);
            deps.extend(sv.resolved_deps());
        }
        deps.retain(|sid| !base.symbols.contains_key(sid));
        base.symbols
            .extend(store.get_symbols_in_snapshot(id, &deps)?);
        let mut extra = BTreeSet::new();
        for path in paths {
            if path.is_empty() {
                continue;
            }
            if let Some(cid) = store.find_container_by_path_in_snapshot(id, &path)? {
                extra.insert(cid);
            } else if let Some(cid) =
                store.find_container_by_path_prefix(id, &format!("{path}/"))?
            {
                // A directory only needs one descendant's path as an existence witness.
                base.containers
                    .extend(store.get_containers_in_snapshot(id, &BTreeSet::from([cid]))?);
            }
        }
        extra.retain(|cid| !seeds.contains(cid));
        let targets = store.get_container_slice(id, &extra)?;
        base.containers.extend(targets.containers);
        base.symbols.extend(targets.symbols);

        let candidates = store.symbols_named_in_snapshot(id, &names)?;
        let parents = candidates
            .values()
            .filter_map(|sv| sv.parent_id.clone())
            .collect();
        base.symbols.extend(candidates);
        base.symbols
            .extend(store.get_symbols_in_snapshot(id, &parents)?);
        Ok(Some(base))
    }

    /// The `order_rank` a symbol appended to `container_id` should get (one past the highest
    /// live member at `tx.base + staged`).
    pub fn next_order_rank(
        &self,
        store: &dyn ObjectStore,
        tx_id: TxId,
        container_id: &str,
    ) -> Result<u64, CommitError> {
        let tx = self.tx(tx_id)?;
        Ok(Self::staged_live_members(store, tx, container_id)?
            .values()
            .map(|sv| sv.order_rank + 1)
            .max()
            .unwrap_or(0))
    }

    /// Materialize the exact `Snapshot` `tx_id` would produce on its base (`base + writes +
    /// container_writes - deleted_containers`, with reconciled `members`). Pure: used by
    /// `run_tests` to project a staged tx before it is committed.
    pub fn tx_overlay_snapshot(
        &self,
        store: &dyn ObjectStore,
        tx_id: TxId,
    ) -> Result<Snapshot, CommitError> {
        let tx = self.tx(tx_id)?;
        let base = store.get_snapshot(&tx.base_snapshot_id)?;
        Ok(Self::overlay(
            &base,
            &tx.writes,
            &BTreeMap::new(),
            tx.container_ops(),
            &tx.order_touched,
            0,
            None,
        ))
    }

    /// The staged view of selected containers for reads and language-local refactorings.
    /// Transitive dependencies are intentionally excluded.
    pub fn tx_overlay_containers(
        store: &dyn ObjectStore,
        tx: &TxHandle,
        container_ids: &BTreeSet<ContainerId>,
    ) -> Result<Snapshot, CommitError> {
        let base = store.get_container_slice(&tx.base_snapshot_id, container_ids)?;
        let writes: BTreeMap<SymbolId, SymbolVersion> = tx
            .writes
            .iter()
            .filter(|(sid, sv)| {
                container_ids.contains(&sv.container_id) || base.symbols.contains_key(*sid)
            })
            .map(|(sid, sv)| (sid.clone(), sv.clone()))
            .collect();
        let containers = tx
            .container_writes
            .iter()
            .filter(|(cid, _)| container_ids.contains(*cid))
            .map(|(cid, c)| (cid.clone(), c.clone()))
            .collect();
        let deleted = tx
            .deleted_containers
            .intersection(container_ids)
            .cloned()
            .collect();
        let order_touched = tx
            .order_touched
            .intersection(container_ids)
            .cloned()
            .collect();
        // The slice is overlaid IN PLACE (#281): a bulk move over a large language slice never
        // holds the base and the overlaid copy at once.
        let mut snapshot = Self::overlay_into(
            base,
            writes,
            ContainerOps {
                writes: &containers,
                deleted: &deleted,
            },
            &order_touched,
        );
        snapshot
            .symbols
            .retain(|_, sv| snapshot.containers.contains_key(&sv.container_id));
        Ok(snapshot)
    }

    /// [`Self::overlay`] of `writes` (no derived writes, `new_ver` 0, no commit stamp) applied
    /// to `snap` in place: the same snapshot, without cloning every base symbol and container.
    /// Only the previous versions of the written symbols are kept, for
    /// [`reconcile_members`].
    fn overlay_into(
        mut snap: Snapshot,
        writes: BTreeMap<SymbolId, SymbolVersion>,
        ops: ContainerOps<'_>,
        order_touched: &BTreeSet<ContainerId>,
    ) -> Snapshot {
        let prev: BTreeMap<SymbolId, SymbolVersion> = writes
            .keys()
            .filter_map(|sid| snap.symbols.get(sid).map(|sv| (sid.clone(), sv.clone())))
            .collect();
        let changed: Vec<SymbolId> = writes.keys().cloned().collect();
        for (sid, mut sv) in writes {
            sv.sym_ver = 0;
            sv.rehash();
            snap.symbols.insert(sid, sv);
        }
        for cid in order_touched {
            if let Some(ctr) = snap.containers.get_mut(cid) {
                ctr.order_ver = 0;
                ctr.rehash();
            }
        }
        apply_container_writes(&mut snap.containers, ops, order_touched, 0);
        reconcile_members(
            &mut snap.containers,
            &prev,
            changed.iter().filter_map(|sid| snap.symbols.get(sid)),
        );
        snap.compute_id();
        snap
    }

    /// Like [`Self::tx_overlay_snapshot`], but over the `O(k)` closure of the containers the tx
    /// touches plus `extra_seeds` (`ObjectStore::get_closure_snapshot`): a staged `run_tests` in
    /// a 61k-file repository never materializes the unchanged containers.
    pub fn tx_overlay_closure(
        &self,
        store: &dyn ObjectStore,
        tx_id: TxId,
        extra_seeds: &BTreeSet<ContainerId>,
    ) -> Result<Snapshot, CommitError> {
        let tx = self.tx(tx_id)?;
        Self::tx_overlay_closure_on(store, tx, &tx.base_snapshot_id, extra_seeds)
    }

    /// [`Self::tx_overlay_closure`] of `tx` over `snapshot_id` instead of `tx.base`: the same
    /// overlay (staged writes, container operations, `members` reconciliation) every commit path
    /// lands, so over the current `HEAD` it is what the touched containers hold once `tx` lands
    /// there now. A post-commit check run under the writer lock reads the merged result here.
    pub fn tx_overlay_closure_on(
        store: &dyn ObjectStore,
        tx: &TxHandle,
        snapshot_id: &str,
        extra_seeds: &BTreeSet<ContainerId>,
    ) -> Result<Snapshot, CommitError> {
        let mut seeds = Self::tx_seed_containers(tx, &[]);
        seeds.extend(tx.container_bases.keys().cloned());
        seeds.extend(extra_seeds.iter().cloned());
        let base = store.get_closure_snapshot(snapshot_id, &seeds)?;
        Ok(Self::overlay(
            &base,
            &tx.writes,
            &BTreeMap::new(),
            tx.container_ops(),
            &tx.order_touched,
            0,
            None,
        ))
    }

    /// Every container an open tx touches: order-touched, created / updated / deleted, and the
    /// containers of staged symbols at BOTH `tx.base` (a move leaves its old container) and the
    /// staged record.
    pub fn tx_touched_containers(
        &self,
        store: &dyn ObjectStore,
        tx_id: TxId,
    ) -> Result<BTreeSet<ContainerId>, CommitError> {
        let tx = self.tx(tx_id)?;
        let mut out = Self::tx_seed_containers(tx, &[]);
        out.extend(tx.container_bases.keys().cloned());
        let ids: BTreeSet<SymbolId> = tx.writes.keys().cloned().collect();
        for sv in store
            .get_symbols_in_snapshot(&tx.base_snapshot_id, &ids)?
            .values()
        {
            out.insert(sv.container_id.clone());
        }
        Ok(out)
    }

    /// Advisory validation of all changes in `tx_id` at `tx.base + staged`. Adapters with
    /// local inputs can avoid the transitive closure. Multi-step tools report these diagnostics
    /// for the complete edit, since per-step diagnostics see half-applied changes.
    pub fn validate_staged(
        &self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
    ) -> Result<Vec<Diagnostic>, CommitError> {
        let tx = self.tx(tx_id)?;
        let mut seeds = Self::tx_seed_containers(tx, &[]);
        seeds.extend(tx.container_bases.keys().cloned());
        let base = Self::advisory_base(store, adapter, tx, seeds, None)?;
        match Self::phase1_check_with(
            adapter,
            &base,
            &tx.writes,
            &tx.order_touched,
            tx.container_ops(),
            true,
        ) {
            Ok(_) => Ok(Vec::new()),
            Err(CommitError::ValidationFailed(diags)) => Ok(diags),
            Err(e) => Err(e),
        }
    }

    /// The per-tx staged-write bound (`StageLimitExceeded` beyond it).
    pub fn max_staged_per_tx(&self) -> usize {
        self.max_staged_per_tx
    }

    /// A copy of open tx `tx_id` to [`Self::restore_tx`] if a multi-step tool call (e.g. a
    /// refactoring `rename_symbol`) fails half-way: such calls are all-or-nothing.
    pub fn checkpoint_tx(&self, tx_id: TxId) -> Result<TxHandle, CommitError> {
        self.tx(tx_id).cloned()
    }

    /// Restore a [`Self::checkpoint_tx`] copy of a STILL OPEN tx (its GC pin is untouched:
    /// staging never moves pins).
    pub fn restore_tx(&mut self, checkpoint: TxHandle) -> Result<(), CommitError> {
        let slot = self
            .txs
            .get_mut(&checkpoint.tx_id)
            .ok_or(CommitError::TxNotFound(checkpoint.tx_id))?;
        if slot.base_snapshot_id != checkpoint.base_snapshot_id {
            return Err(CommitError::TxNotFound(checkpoint.tx_id));
        }
        *slot = checkpoint;
        Ok(())
    }

    /// Hold a DETACHED copy of a tx another engine owns (and pins), e.g. so a host can run a
    /// tx-scoped tool call on a scratch engine outside the owner's lock. No pin is taken: the
    /// owning engine's pin keeps the base snapshot alive. Returns the copy it replaced, if any.
    /// Hand the result back with [`Self::release_detached_tx`] + the owner's
    /// [`Self::restore_tx`]; never `commit` / `abort` a detached copy.
    pub fn adopt_detached_tx(&mut self, tx: TxHandle) -> Option<TxHandle> {
        self.txs.insert(tx.tx_id, tx)
    }

    /// Remove a [`Self::adopt_detached_tx`] copy WITHOUT touching any pin.
    pub fn release_detached_tx(&mut self, tx_id: TxId) -> Option<TxHandle> {
        self.txs.remove(&tx_id)
    }

    /// Begin a handle-only transaction pinned to current `HEAD` of `target_ref` (O(1) RAM).
    pub fn begin_tx(
        &mut self,
        store: &mut dyn ObjectStore,
        agent_id: impl Into<AgentId>,
        target_ref: impl Into<RefName>,
    ) -> Result<TxId, CommitError> {
        let target_ref = target_ref.into();
        let base_commit_id = store.get_ref(&target_ref)?;
        let commit = store.get_commit(&base_commit_id)?;
        // Never hand out an id that is still open (e.g. a hydrated tx or a host-reserved id).
        while self.txs.contains_key(&self.next_tx_id) {
            self.next_tx_id += 1;
        }
        let tx_id = self.next_tx_id;
        self.next_tx_id += 1;

        // Pin base snapshot BEFORE returning tx handle (GC safety invariant).
        store.pin_snapshot(&self.pin_key(tx_id), commit.snapshot_id.clone())?;

        self.txs.insert(
            tx_id,
            TxHandle {
                tx_id,
                agent_id: agent_id.into(),
                target_ref,
                base_commit: base_commit_id,
                base_snapshot_id: commit.snapshot_id,
                writes: BTreeMap::new(),
                order_touched: BTreeSet::new(),
                contract_overrides: BTreeMap::new(),
                container_writes: BTreeMap::new(),
                deleted_containers: BTreeSet::new(),
                container_bases: BTreeMap::new(),
                unresolved_ratchet: self.unresolved_ratchet,
            },
        );
        Ok(tx_id)
    }

    /// Stage a symbol write (enforcing `max_staged_per_tx` RAM bound) and return
    /// advisory diagnostics against `tx.base + tx.writes` (never rejects a staged write).
    ///
    /// Every staged body edit is re-analysed by the adapter first: `refs` and `contract` are
    /// recomputed from the new body before rehashing (see [`Self::stage_write_with_contract`]).
    pub fn stage_write(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        symbol: SymbolVersion,
        touched_containers: BTreeSet<ContainerId>,
    ) -> Result<Vec<Diagnostic>, CommitError> {
        self.stage_write_with_contract(store, adapter, tx_id, symbol, touched_containers, None)
    }

    /// [`Self::stage_write`] with an optional explicit contract override.
    ///
    /// Soundness (`proofs/SACE/Extract.lean`, `models/extract.qnt`): Phase 2's outgoing-dependency
    /// guard and every reverse-impact query read the STORED `refs` / `contract`. If a body edit kept
    /// the previous ones, a newly added call would be invisible to the staleness guards and a changed
    /// signature would not change the face, so a broken commit could land. Therefore, whenever the
    /// body of a live symbol differs from its version at `tx.base` (or the symbol is new), this calls
    /// [`LanguageAdapter::analyze_symbol`] on `base + staged writes` and stores the returned refs and
    /// contract. `contract_override` (an explicit `contract_surface`) replaces only the contract; refs
    /// are always re-extracted. Analysis errors fail the write (fail closed).
    ///
    /// A live symbol must target a container that exists at `tx.base + staged`
    /// (`ContainerNotFound` otherwise, e.g. `move_symbol` into a deleted container).
    pub fn stage_write_with_contract(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        symbol: SymbolVersion,
        touched_containers: BTreeSet<ContainerId>,
        contract_override: Option<Contract>,
    ) -> Result<Vec<Diagnostic>, CommitError> {
        // Policy admits the staged overlay BEFORE the advisory (possibly compiler-backed)
        // `validate_scoped`, so a denied write fails fast without running the checker (#259).
        // Validation only reads the overlay: staged state and diagnostics are unchanged.
        let (overlay, check_set) =
            self.stage_with_policy(store, Some(adapter), tx_id, |engine| {
                engine.stage_write_with_contract_inner(
                    store,
                    adapter,
                    tx_id,
                    symbol,
                    touched_containers,
                    contract_override,
                )
            })?;
        Ok(adapter
            .validate_scoped_with_hints(&overlay, &check_set, ValidationHints::ADVISORY)
            .err()
            .unwrap_or_default())
    }

    fn stage_write_with_contract_inner(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        mut symbol: SymbolVersion,
        touched_containers: BTreeSet<ContainerId>,
        contract_override: Option<Contract>,
    ) -> Result<(Snapshot, BTreeSet<SymbolId>), CommitError> {
        let tx = self.tx(tx_id)?;
        let sym_id = symbol.symbol_id.clone();
        if !tx.writes.contains_key(&sym_id) {
            self.check_stage_limit(tx, 1)?;
        }
        if symbol.alive && Self::staged_container(store, tx, &symbol.container_id)?.is_none() {
            return Err(CommitError::ContainerNotFound(symbol.container_id.clone()));
        }

        let seed_ctrs = Self::tx_seed_containers(tx, &[symbol.container_id.as_str()]);
        let mut seed_ctrs = seed_ctrs;
        seed_ctrs.extend(touched_containers.iter().cloned());
        let base_snapshot = Self::advisory_base(store, adapter, tx, seed_ctrs, Some(&symbol))?;
        let ops = tx.container_ops();

        // Analyse when the body (or a previously re-extracted cache, e.g. an edit then a revert in
        // the same tx) differs from the base version. A later write never inherits stale refs.
        if needs_analysis(&symbol, base_snapshot.symbols.get(&sym_id)) {
            let probe_sym = analysis_probe(&symbol, base_snapshot.symbols.get(&sym_id));
            let mut probe_writes = tx.writes.clone();
            probe_writes.insert(sym_id.clone(), probe_sym.clone());
            let mut probe_touched = tx.order_touched.clone();
            probe_touched.extend(touched_containers.iter().cloned());
            let probe = Self::overlay(
                &base_snapshot,
                &probe_writes,
                &BTreeMap::new(),
                ops,
                &probe_touched,
                0,
                None,
            );
            symbol = analyze_one(adapter, &probe, &probe_sym, contract_override.as_ref())?;
        } else if let Some(contract) = &contract_override {
            symbol.contract = adapter.finalize_contract(&symbol, contract);
        }

        symbol.rehash();
        let tx = self
            .txs
            .get_mut(&tx_id)
            .ok_or(CommitError::TxNotFound(tx_id))?;
        match contract_override {
            Some(c) => {
                tx.contract_overrides.insert(sym_id.clone(), c);
            }
            None => {
                tx.contract_overrides.remove(&sym_id);
            }
        }
        tx.writes.insert(sym_id.clone(), symbol);
        tx.order_touched.extend(touched_containers);

        let derived = adapter.compute_derived_writes(&base_snapshot, &tx.writes);
        let overlay = Self::overlay(
            &base_snapshot,
            &tx.writes,
            &derived,
            tx.container_ops(),
            &tx.order_touched,
            0,
            None,
        );
        Ok((overlay, BTreeSet::from([sym_id])))
    }

    /// Stage a brand-new symbol (`create_symbol`).
    ///
    /// Validates that the target container is alive at `tx.base + staged`, that `symbol_id` is
    /// unused (`SymbolExists`) and that no live symbol at `tx.base + staged` owns the same
    /// `(container_id, parent_id, namespace, display_name)` (`ScopeCollision`), then stages it exactly like
    /// [`Self::stage_write_with_contract`] (refs + contract auto-extracted by `analyze_symbol`) and
    /// returns advisory diagnostics. Phase 2 re-checks scope uniqueness and the live container
    /// against `HEAD`, so a concurrent same-name create or container delete is still rejected.
    pub fn stage_create_symbol(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        mut symbol: SymbolVersion,
        contract_override: Option<Contract>,
    ) -> Result<Vec<Diagnostic>, CommitError> {
        let tx = self.tx(tx_id)?;
        let sid = symbol.symbol_id.clone();
        if sid.trim().is_empty() {
            return Err(CommitError::SymbolExists(sid));
        }
        if Self::staged_container(store, tx, &symbol.container_id)?.is_none() {
            return Err(CommitError::ContainerNotFound(symbol.container_id.clone()));
        }
        symbol.alive = true;
        let key = symbol.scope_key();
        if let Some((existing, _)) = tx
            .writes
            .iter()
            .find(|(_, sv)| sv.alive && sv.scope_key() == key)
        {
            return Err(CommitError::ScopeCollision {
                key: Box::new(key),
                existing: existing.clone(),
            });
        }
        let exclude: BTreeSet<SymbolId> = tx.writes.keys().cloned().collect();
        if let Some(existing) =
            store.find_scope_collision_in_snapshot(&tx.base_snapshot_id, &key, &exclude)?
        {
            return Err(CommitError::ScopeCollision {
                key: Box::new(key),
                existing,
            });
        }
        if tx.writes.contains_key(&sid)
            || store
                .get_symbol_in_snapshot(&tx.base_snapshot_id, &sid)?
                .is_some()
        {
            return Err(CommitError::SymbolExists(sid));
        }
        symbol.rehash();
        self.stage_write_with_contract(
            store,
            adapter,
            tx_id,
            symbol,
            BTreeSet::new(),
            contract_override,
        )
    }

    /// Stage a new container (`create_container`). `path_meta` must be a safe relative path and
    /// neither its `container_id` nor its `path_meta` may exist at `tx.base + staged`.
    pub fn stage_create_container(
        &mut self,
        store: &dyn ObjectStore,
        tx_id: TxId,
        container: Container,
    ) -> Result<(), CommitError> {
        self.stage_with_policy(store, None, tx_id, |engine| {
            engine.stage_create_container_inner(store, tx_id, container)
        })
    }

    fn stage_create_container_inner(
        &mut self,
        store: &dyn ObjectStore,
        tx_id: TxId,
        mut container: Container,
    ) -> Result<(), CommitError> {
        let tx = self.tx(tx_id)?;
        validate_container_path(&container.path_meta)?;
        self.check_path_policy(&container.path_meta)?;
        let cid = container.container_id.clone();
        if cid.trim().is_empty() || cid.contains('\0') {
            return Err(CommitError::InvalidPath(format!(
                "invalid container_id `{cid}`"
            )));
        }
        self.check_stage_limit(tx, 1)?;
        let base_view = StoreView {
            store,
            snapshot_id: &tx.base_snapshot_id,
        };
        if tx.container_writes.contains_key(&cid)
            || tx.deleted_containers.contains(&cid)
            || base_view.container(&cid)?.is_some()
        {
            return Err(CommitError::ContainerConflict(vec![cid]));
        }
        if let Some(other) = tx
            .container_writes
            .values()
            .find(|c| c.path_meta == container.path_meta)
        {
            return Err(CommitError::ContainerConflict(vec![
                other.container_id.clone(),
                cid,
            ]));
        }
        if let Some(owner) = base_view.container_by_path(&container.path_meta)?
            && !tx.deleted_containers.contains(&owner)
        {
            return Err(CommitError::ContainerConflict(vec![owner, cid]));
        }
        container.members.clear();
        container.order_ver = 0;
        container.rehash();
        let tx = self
            .txs
            .get_mut(&tx_id)
            .ok_or(CommitError::TxNotFound(tx_id))?;
        tx.container_bases.entry(cid.clone()).or_insert(None);
        tx.container_writes.insert(cid, container);
        Ok(())
    }

    /// Stage a container deletion (`delete_container`).
    ///
    /// With `cascade_symbols`, every live symbol of the container at `tx.base + staged` is staged
    /// as a tombstone; without it, any live symbol fails the call with `ContainerNotEmpty`. A
    /// container created earlier in this tx is simply un-staged. Returns advisory diagnostics for
    /// every live caller of a tombstoned symbol (outside the deleted set), plus the adapter's
    /// scoped validation of those callers on the overlay.
    pub fn stage_delete_container(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        container_id: ContainerId,
        cascade_symbols: bool,
    ) -> Result<Vec<Diagnostic>, CommitError> {
        self.stage_with_policy(store, Some(adapter), tx_id, |engine| {
            engine.stage_delete_container_inner(
                store,
                adapter,
                tx_id,
                container_id,
                cascade_symbols,
            )
        })
    }

    fn stage_delete_container_inner(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        container_id: ContainerId,
        cascade_symbols: bool,
    ) -> Result<Vec<Diagnostic>, CommitError> {
        let tx = self.tx(tx_id)?;
        let Some(container) = Self::staged_container(store, tx, &container_id)? else {
            return Err(CommitError::ContainerNotFound(container_id));
        };
        self.check_path_policy(&container.path_meta)?;
        let live = Self::staged_live_members(store, tx, &container_id)?;
        if !live.is_empty() && !cascade_symbols {
            return Err(CommitError::ContainerNotEmpty {
                container_id,
                live_symbols: live.into_keys().collect(),
            });
        }
        let base_record = StoreView {
            store,
            snapshot_id: &tx.base_snapshot_id,
        }
        .container(&container_id)?;
        let created_here = tx.container_writes.contains_key(&container_id)
            && tx.container_bases.get(&container_id) == Some(&None);
        let new_items = live.keys().filter(|s| !tx.writes.contains_key(*s)).count()
            + usize::from(!created_here && !tx.container_writes.contains_key(&container_id));
        self.check_stage_limit(tx, new_items)?;

        // Callers of every tombstoned symbol that survive this tx (advisory only).
        let mut callers: BTreeSet<SymbolId> = BTreeSet::new();
        for sid in live.keys() {
            callers.extend(store.reverse_callers_in_snapshot(&tx.base_snapshot_id, sid)?);
            for (other, sv) in &tx.writes {
                if sv.alive && sv.resolved_deps().contains(sid) {
                    callers.insert(other.clone());
                }
            }
        }
        callers.retain(|c| !live.contains_key(c));
        let caller_syms = store.get_symbols_in_snapshot(&tx.base_snapshot_id, &callers)?;
        let mut diags = Vec::new();
        for caller in &callers {
            let current = tx.writes.get(caller).or_else(|| caller_syms.get(caller));
            let Some(csv) = current.filter(|c| c.alive) else {
                continue;
            };
            for dep in csv
                .resolved_deps()
                .intersection(&live.keys().cloned().collect())
            {
                diags.push(Diagnostic {
                    symbol_id: caller.clone(),
                    line: 1,
                    message: format!(
                        "references `{dep}`, which is tombstoned by delete_container(`{container_id}`)"
                    ),
                    suggestion: Some(format!(
                        "update or delete `{caller}` in this tx before committing"
                    )),
                });
            }
        }

        let caller_ctrs: Vec<String> = caller_syms
            .values()
            .map(|sv| sv.container_id.clone())
            .collect();
        let extra: Vec<&str> = caller_ctrs.iter().map(String::as_str).collect();
        let mut seeds = Self::tx_seed_containers(tx, &extra);
        seeds.extend(disk_drift_seeds(store, &tx.target_ref));
        let base_slice = store.get_closure_snapshot(&tx.base_snapshot_id, &seeds)?;

        let tx = self
            .txs
            .get_mut(&tx_id)
            .ok_or(CommitError::TxNotFound(tx_id))?;
        for (sid, sv) in live {
            tx.contract_overrides.remove(&sid);
            tx.writes.insert(sid, sv.deleted());
        }
        tx.container_writes.remove(&container_id);
        if created_here {
            tx.container_bases.remove(&container_id);
        } else {
            tx.container_bases
                .entry(container_id.clone())
                .or_insert(base_record);
            tx.deleted_containers.insert(container_id);
        }

        let alive_callers: BTreeSet<SymbolId> = diags.iter().map(|d| d.symbol_id.clone()).collect();
        if !alive_callers.is_empty() {
            let overlay = Self::overlay(
                &base_slice,
                &tx.writes,
                &BTreeMap::new(),
                tx.container_ops(),
                &tx.order_touched,
                0,
                None,
            );
            if let Err(more) = adapter.validate_scoped_with_hints(
                &overlay,
                &alive_callers,
                ValidationHints::ADVISORY,
            ) {
                diags.extend(more);
            }
        }
        Ok(diags)
    }

    /// Stage new `external_imports` for a container (`update_container_imports`), then re-analyse
    /// and validate every live member of that container at `tx.base + staged` under the new
    /// imports. A member whose re-extracted `refs` changed is re-staged with them (so the stored
    /// edges match the bindings being committed). Returns advisory diagnostics.
    pub fn stage_update_container_imports(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        container_id: ContainerId,
        external_imports: Vec<String>,
    ) -> Result<Vec<Diagnostic>, CommitError> {
        self.stage_with_policy(store, Some(adapter), tx_id, |engine| {
            engine.stage_update_container_imports_inner(
                store,
                adapter,
                tx_id,
                container_id,
                external_imports,
            )
        })
    }

    fn stage_update_container_imports_inner(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        container_id: ContainerId,
        external_imports: Vec<String>,
    ) -> Result<Vec<Diagnostic>, CommitError> {
        let tx = self.tx(tx_id)?;
        let Some(mut next) = Self::staged_container(store, tx, &container_id)? else {
            return Err(CommitError::ContainerNotFound(container_id));
        };
        self.check_path_policy(&next.path_meta)?;
        if !tx.container_writes.contains_key(&container_id) {
            self.check_stage_limit(tx, 1)?;
        }
        let changed_lines: Vec<String> = next
            .external_imports
            .iter()
            .filter(|l| !external_imports.contains(l))
            .chain(
                external_imports
                    .iter()
                    .filter(|l| !next.external_imports.contains(l)),
            )
            .cloned()
            .collect();
        next.external_imports = external_imports;
        next.rehash();
        let base_record = StoreView {
            store,
            snapshot_id: &tx.base_snapshot_id,
        }
        .container(&container_id)?;
        let live = Self::staged_live_members(store, tx, &container_id)?;
        let (names, wildcard) = import_line_names(&changed_lines);
        let mut seeds = Self::tx_seed_containers(tx, &[container_id.as_str()]);
        seeds.extend(disk_drift_seeds(store, &tx.target_ref));
        // The closure follows only EXISTING edges and `dep_order`, so a target an added line
        // newly binds is not in it yet: seed it explicitly, or re-analysis cannot bind to it.
        seeds.extend(import_target_seeds(
            store,
            &tx.base_snapshot_id,
            &names,
            wildcard,
            live.values(),
        )?);
        let base_slice = store.get_closure_snapshot(&tx.base_snapshot_id, &seeds)?;

        let tx = self
            .txs
            .get_mut(&tx_id)
            .ok_or(CommitError::TxNotFound(tx_id))?;
        tx.container_bases
            .entry(container_id.clone())
            .or_insert(base_record);
        tx.container_writes.insert(container_id, next);

        let overlay = Self::overlay(
            &base_slice,
            &tx.writes,
            &BTreeMap::new(),
            tx.container_ops(),
            &tx.order_touched,
            0,
            None,
        );
        let mut restaged: Vec<SymbolVersion> = Vec::new();
        for sv in live.values() {
            let current = overlay.symbols.get(&sv.symbol_id).unwrap_or(sv);
            // Only a member mentioning a name bound by an added / removed line can rebind
            // (every member when a changed line is a wildcard / glob import).
            if !wildcard && identifier_tokens(&current.body).is_disjoint(&names) {
                continue;
            }
            let analyzed = analyze_one(
                adapter,
                &overlay,
                current,
                tx.contract_overrides.get(&sv.symbol_id),
            )?;
            if analyzed.refs != current.refs || analyzed.contract != current.contract {
                restaged.push(analyzed);
            }
        }
        let limit = self.max_staged_per_tx;
        let tx = self
            .txs
            .get_mut(&tx_id)
            .ok_or(CommitError::TxNotFound(tx_id))?;
        for sv in restaged {
            if !tx.writes.contains_key(&sv.symbol_id) && tx.staged_len() >= limit {
                return Err(CommitError::StageLimitExceeded { tx_id, limit });
            }
            tx.writes.insert(sv.symbol_id.clone(), sv);
        }
        let derived = adapter.compute_derived_writes(&base_slice, &tx.writes);
        let overlay = Self::overlay(
            &base_slice,
            &tx.writes,
            &derived,
            tx.container_ops(),
            &tx.order_touched,
            0,
            None,
        );
        let check: BTreeSet<SymbolId> = live.into_keys().collect();
        if check.is_empty() {
            return Ok(Vec::new());
        }
        Ok(adapter
            .validate_scoped_with_hints(&overlay, &check, ValidationHints::ADVISORY)
            .err()
            .unwrap_or_default())
    }

    /// Interactive `rebase_tx` (§4.2, §5.3):
    /// Advances `tx.base` to current `HEAD` using safe two-step pinning (pin new -> unpin old),
    /// keeps all staged writes AND container operations, reports container conflicts,
    /// re-analyses staged writes against the new base, and returns fresh advisory diagnostics.
    ///
    /// Issue #63: a staged rank-only re-rank (a sibling a mid-container `create_symbol` only
    /// shifted) carries `HEAD`'s latest record forward. A symbol both this tx and `HEAD` changed
    /// since the tx base fails the rebase closed with [`CommitError::WriteConflict`], leaving the
    /// tx (base, pin and staged writes) exactly as it was.
    ///
    /// `O(k)`: the old base and `HEAD` are read only through point queries (the staged symbols
    /// and containers) plus ONE closure slice of `HEAD` around everything the tx touches
    /// (`ObjectStore::get_closure_snapshot`, the same slice `commit` validates against), so a
    /// rebase never materializes a 39k-container snapshot (two full `get_snapshot` loads took
    /// 6.5 s on the Worth field-trial DB).
    pub fn rebase_tx(
        &mut self,
        store: &mut dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
    ) -> Result<RebaseReport, CommitError> {
        let mut tx = self.tx(tx_id)?.clone();

        let head_cid = store.get_ref(&tx.target_ref)?;
        let head_commit = store.get_commit(&head_cid)?;
        let head_snap_id = head_commit.snapshot_id;

        // Two-step safe GC rebase: pin new snapshot BEFORE dropping old pin (`proofs/SACE/GC.lean`)!
        let pin = self.pin_key(tx_id);
        store.pin_snapshot(&pin, head_snap_id.clone())?;

        let write_ids: BTreeSet<SymbolId> = tx.writes.keys().cloned().collect();
        let old_syms = store.get_symbols_in_snapshot(&tx.base_snapshot_id, &write_ids)?;
        let head_syms = store.get_symbols_in_snapshot(&head_snap_id, &write_ids)?;
        // Issue #63: a sibling this tx only re-ranked (a mid-container `create_symbol` staged a
        // rank-only clone of it) carries HEAD's record forward, so a stale pre-rebase clone never
        // reverts a concurrent edit or resurrects a concurrent delete. Applied to the local copy
        // only: nothing reaches the engine unless the whole rebase succeeds.
        let reconciled = carry_head_through_rank_only_writes(
            &mut tx.writes,
            &tx.contract_overrides,
            &old_syms,
            &head_syms,
        );
        // A symbol this tx genuinely wrote that HEAD ALSO changed since the tx base is a real
        // double edit. Advancing the base past it would let `commit` overwrite HEAD's change
        // (guard 1 compares against the new base), so the rebase fails closed: the pin goes back
        // to the old base and the tx stays exactly as it was (its `commit` keeps failing with the
        // same `WriteConflict`; abort and redo the edit on top of HEAD).
        let conflicting_symbols: Vec<SymbolId> = write_ids
            .iter()
            .filter(|sid| !reconciled.contains(*sid))
            .filter(|sid| {
                old_syms.get(*sid).map_or(0, |s| s.sym_ver)
                    != head_syms.get(*sid).map_or(0, |s| s.sym_ver)
            })
            .cloned()
            .collect();
        if !conflicting_symbols.is_empty() {
            store.narrow_pin(&pin, tx.base_snapshot_id.clone())?;
            return Err(CommitError::WriteConflict(conflicting_symbols));
        }
        // Container ops: an op whose staged-against record still matches HEAD stays valid. A
        // concurrent `external_imports`-only edit of a container this tx also re-imports is 3-way
        // merged (HEAD's list, minus this tx's removals, plus its additions) and acknowledged;
        // every other concurrent change stays a conflict that `commit` rejects.
        let touched = tx.container_ops().touched();
        let old_ctrs = store.get_containers_in_snapshot(&tx.base_snapshot_id, &touched)?;
        let head_ctrs = store.get_containers_in_snapshot(&head_snap_id, &touched)?;
        let mut conflicting_containers = Vec::new();
        let mut merged_containers = Vec::new();
        for cid in touched {
            let expected = tx
                .container_bases
                .get(&cid)
                .cloned()
                .unwrap_or_else(|| old_ctrs.get(&cid).cloned());
            let head_c = head_ctrs.get(&cid);
            let mut path_taken = false;
            if expected.is_none()
                && let Some(c) = tx.container_writes.get(&cid)
            {
                path_taken = store
                    .find_container_by_path_in_snapshot(&head_snap_id, &c.path_meta)?
                    .is_some_and(|owner| owner != cid);
            }
            if path_taken {
                conflicting_containers.push(cid);
                continue;
            }
            if same_container_meta(expected.as_ref(), head_c) {
                continue;
            }
            match (expected.as_ref(), head_c, tx.container_writes.get(&cid)) {
                (Some(exp), Some(head), Some(staged))
                    if same_container_meta(
                        Some(&with_imports(exp, &head.external_imports)),
                        Some(head),
                    ) && same_container_meta(
                        Some(&with_imports(exp, &staged.external_imports)),
                        Some(staged),
                    ) =>
                {
                    let merged = merge_imports(
                        &exp.external_imports,
                        &staged.external_imports,
                        &head.external_imports,
                    );
                    let next = with_imports(head, &merged);
                    tx.container_bases.insert(cid.clone(), Some(head.clone()));
                    tx.container_writes.insert(cid.clone(), next);
                    merged_containers.push(cid);
                }
                _ => conflicting_containers.push(cid),
            }
        }
        let ops = tx.container_ops();

        // The closure slice of HEAD every later step reads: the tx's own containers (staged, at
        // the old base AND at HEAD, so a concurrent move is covered), the containers of the
        // staged writes' current dependencies, and their cross-language contract peers.
        let mut seeds = Self::tx_seed_containers(&tx, &[]);
        seeds.extend(tx.container_bases.keys().cloned());
        seeds.extend(old_syms.values().map(|sv| sv.container_id.clone()));
        seeds.extend(head_syms.values().map(|sv| sv.container_id.clone()));
        let mut dep_ids: BTreeSet<SymbolId> = BTreeSet::new();
        for sv in tx.writes.values() {
            dep_ids.extend(sv.resolved_deps());
        }
        dep_ids.retain(|d| !tx.writes.contains_key(d));
        for dep in store
            .get_symbols_in_snapshot(&head_snap_id, &dep_ids)?
            .values()
        {
            seeds.insert(dep.container_id.clone());
        }
        seeds.extend(contract_peer_seeds(
            store,
            adapter,
            &head_snap_id,
            tx.writes.values(),
        )?);
        seeds.extend(disk_drift_seeds(store, &tx.target_ref));
        let head_slice = store.get_closure_snapshot(&head_snap_id, &seeds)?;

        // Re-resolve every staged body against the NEW base (its bindings may have changed).
        let staged_writes = reanalyze_writes(
            adapter,
            &head_slice,
            &tx.writes,
            ops,
            &tx.order_touched,
            &tx.contract_overrides,
        )?;
        let derived = adapter.compute_derived_writes(&head_slice, &staged_writes);
        if crate::policy::is_active(&self.policy, &self.caller_policy_scope) {
            let mut next = tx.clone();
            next.writes.clone_from(&staged_writes);
            if let Err(error) = Self::check_commit_policy_with_adapter(
                store,
                &next,
                &head_snap_id,
                &derived,
                &self.policy,
                &self.caller_policy_scope,
                self.test_classifier,
                Some(adapter),
            ) {
                store.narrow_pin(&pin, tx.base_snapshot_id.clone())?;
                return Err(error);
            }
        }
        if let Some(t) = self.txs.get_mut(&tx_id) {
            t.base_commit.clone_from(&head_cid);
            t.base_snapshot_id.clone_from(&head_snap_id);
            t.writes.clone_from(&staged_writes);
            t.container_writes.clone_from(&tx.container_writes);
            t.container_bases.clone_from(&tx.container_bases);
        }
        store.narrow_pin(&pin, head_snap_id.clone())?;

        let overlay = Self::overlay(
            &head_slice,
            &staged_writes,
            &derived,
            ops,
            &tx.order_touched,
            0,
            None,
        );
        let mut check_set: BTreeSet<SymbolId> = staged_writes.keys().cloned().collect();
        for (sid, sv) in overlay.live_symbols() {
            if ops.writes.contains_key(&sv.container_id) {
                check_set.insert(sid.clone());
            }
        }
        let advisory_diagnostics = match adapter.validate_scoped_with_hints(
            &overlay,
            &check_set,
            ValidationHints::ADVISORY,
        ) {
            Ok(()) => Vec::new(),
            Err(d) => d,
        };

        Ok(RebaseReport {
            tx_id,
            new_base_commit: head_cid,
            new_base_snapshot: head_snap_id,
            conflicting_symbols,
            advisory_diagnostics,
            conflicting_containers,
            merged_containers,
        })
    }

    /// Abort a transaction and release its GC pin: with a successful commit, the ONLY way a
    /// tx closes (a rejected commit keeps it open for a fix-and-retry).
    pub fn abort(&mut self, store: &mut dyn ObjectStore, tx_id: TxId) -> Result<(), CommitError> {
        self.txs
            .remove(&tx_id)
            .ok_or(CommitError::TxNotFound(tx_id))?;
        store.unpin(&self.pin_key(tx_id));
        Ok(())
    }

    /// Guard 1 refinement: a symbol this tx CREATES (absent at its base) that another agent
    /// concurrently created on `HEAD` with the same id and the same live scope is reported as
    /// the scope collision it is (importer-scheme ids are derived from path + name).
    fn concurrent_create(
        sym_id: &SymbolId,
        staged: &SymbolVersion,
        absent_at_base: bool,
        head: Option<&SymbolVersion>,
    ) -> Option<CommitError> {
        let head = head?;
        (absent_at_base && staged.alive && head.alive && head.scope_key() == staged.scope_key())
            .then(|| CommitError::ScopeCollision {
                key: Box::new(staged.scope_key()),
                existing: sym_id.clone(),
            })
    }

    /// Phase 1 (pure, runnable outside the write lock): scoped validation on `check_snapshot`.
    pub fn phase1_check(
        adapter: &dyn LanguageAdapter,
        check_snapshot: &Snapshot,
        writes: &BTreeMap<SymbolId, SymbolVersion>,
        order_touched: &BTreeSet<ContainerId>,
    ) -> Result<CheckedTx, CommitError> {
        Self::phase1_check_full(
            adapter,
            check_snapshot,
            writes,
            order_touched,
            ContainerOps::none(),
        )
    }

    /// [`Self::phase1_check`] including the tx's container operations: the overlay carries the
    /// created / updated / deleted containers, every live member of a container whose metadata
    /// the tx rewrites (e.g. its `external_imports`) joins the checked set, and every live written
    /// symbol must sit in a container that exists in the overlay.
    pub fn phase1_check_full(
        adapter: &dyn LanguageAdapter,
        check_snapshot: &Snapshot,
        writes: &BTreeMap<SymbolId, SymbolVersion>,
        order_touched: &BTreeSet<ContainerId>,
        ops: ContainerOps<'_>,
    ) -> Result<CheckedTx, CommitError> {
        Self::phase1_check_with(adapter, check_snapshot, writes, order_touched, ops, false)
    }

    /// [`Self::phase1_check_full`]; `advisory` marks a check whose failures are only reported
    /// (`validate_staged`) and that `commit` repeats without it ([`ValidationHints::advisory`]).
    fn phase1_check_with(
        adapter: &dyn LanguageAdapter,
        check_snapshot: &Snapshot,
        writes: &BTreeMap<SymbolId, SymbolVersion>,
        order_touched: &BTreeSet<ContainerId>,
        ops: ContainerOps<'_>,
        advisory: bool,
    ) -> Result<CheckedTx, CommitError> {
        let derived_writes = adapter.compute_derived_writes(check_snapshot, writes);
        let overlay = Self::overlay(
            check_snapshot,
            writes,
            &derived_writes,
            ops,
            order_touched,
            0,
            None,
        );

        // Compute exact scoped check set (NEVER the whole repo!):
        // 1. All written & derived symbols
        let mut checked_set: BTreeSet<SymbolId> = writes
            .keys()
            .chain(derived_writes.keys())
            .cloned()
            .collect();

        // 2. Every impacted dependent of any symbol whose public face changed
        for sym_id in writes.keys().chain(derived_writes.keys()) {
            let old_face = check_snapshot.symbols.get(sym_id).map(SymbolVersion::face);
            let new_face = overlay.symbols.get(sym_id).map(SymbolVersion::face);
            if old_face != new_face {
                checked_set.extend(adapter.impacted(&overlay, sym_id));
            }
        }

        // 3. Every live symbol residing in an `order_touched` container, or in a container whose
        //    metadata this tx rewrites (`update_container_imports` re-validates all its members)
        if !order_touched.is_empty() || !ops.writes.is_empty() {
            for (sym_id, sv) in overlay.live_symbols() {
                if order_touched.contains(&sv.container_id)
                    || ops.writes.contains_key(&sv.container_id)
                {
                    checked_set.insert(sym_id.clone());
                }
            }
        }

        // Index all live peers once. The checked set may include many dependents.
        let mut scope_members: BTreeMap<ScopeKey, Vec<&SymbolId>> = BTreeMap::new();
        if !checked_set.is_empty() {
            for (sym_id, symbol) in overlay.live_symbols() {
                scope_members
                    .entry(symbol.scope_key())
                    .or_default()
                    .push(sym_id);
            }
        }

        // Check container existence for writes, then references and scope for checked symbols.
        let mut core_diags = Vec::new();
        for (sym_id, sv) in writes {
            if sv.alive && !overlay.containers.contains_key(&sv.container_id) {
                core_diags.push(Diagnostic {
                    symbol_id: sym_id.clone(),
                    line: 1,
                    message: format!("container `{}` does not exist", sv.container_id),
                    suggestion: Some("create_container first, or move the symbol".into()),
                });
            }
        }
        for sym_id in &checked_set {
            if let Some(sv) = overlay.symbols.get(sym_id)
                && sv.alive
            {
                for dep in sv.resolved_deps() {
                    let dep_alive = overlay.symbols.get(&dep).is_some_and(|d| d.alive);
                    if !dep_alive {
                        core_diags.push(Diagnostic {
                            symbol_id: sym_id.clone(),
                            line: 1,
                            message: format!("dangling resolved reference to `{dep}`"),
                            suggestion: Some(format!(
                                "remove reference to `{dep}` or create it in this tx"
                            )),
                        });
                    }
                }
                let key = sv.scope_key();
                let Some(peers) = scope_members.get(&key) else {
                    continue;
                };
                for &other_id in peers {
                    if other_id == sym_id {
                        continue;
                    }
                    core_diags.push(Diagnostic {
                        symbol_id: sym_id.clone(),
                        line: 1,
                        message: format!("scope collision on {key} with `{other_id}`"),
                        suggestion: Some("rename one of the symbols or change namespace".into()),
                    });
                }
            }
        }
        if !core_diags.is_empty() {
            return Err(CommitError::ValidationFailed(core_diags));
        }

        let direct_packages_only = ops.is_empty()
            && order_touched.is_empty()
            && !writes.is_empty()
            && derived_writes.is_empty()
            && checked_set.len() == writes.len()
            && writes.iter().all(|(sym_id, sv)| {
                checked_set.contains(sym_id)
                    && sv.alive
                    && check_snapshot.symbols.get(sym_id).is_some_and(|old| {
                        old.alive
                            && old.container_id == sv.container_id
                            && old.parent_id == sv.parent_id
                            && old.language == sv.language
                            && old.kind == sv.kind
                            && old.namespace == sv.namespace
                            && old.display_name == sv.display_name
                            && old.visibility == sv.visibility
                            && old.face() == sv.face()
                            && adapter.classify_compat(&old.contract, &sv.contract)
                                == crate::adapter::CompatClass::Identical
                    })
            });

        // Adapter-specific scoped validation (type check, shadowing, structural, ordering)
        adapter
            .validate_scoped_with_hints(
                &overlay,
                &checked_set,
                ValidationHints {
                    direct_packages_only,
                    advisory,
                },
            )
            .map_err(CommitError::ValidationFailed)?;

        Ok(CheckedTx {
            check_snapshot: check_snapshot.clone(),
            derived_writes,
            checked_set,
            overlay,
        })
    }

    /// Check whether `checked` is stale relative to current `head_snap` (Phase 2 inside lock).
    /// Implements EVERY guard proven in `proofs/SACE/Commit.lean`, plus the authoring guards:
    /// a checked symbol's container changed its `external_imports` (or existence), or the live
    /// members of a container this tx rewrites changed, between `check_snapshot` and `HEAD`.
    pub fn is_stale(
        adapter: &dyn LanguageAdapter,
        head_snap: &Snapshot,
        tx: &TxHandle,
        checked: &CheckedTx,
    ) -> bool {
        let ops = tx.container_ops();
        let all_written: BTreeSet<&SymbolId> = tx
            .writes
            .keys()
            .chain(checked.derived_writes.keys())
            .collect();

        // (a) Derived write conflict against check_snapshot
        for sym_id in checked.derived_writes.keys() {
            let head_ver = head_snap.symbols.get(sym_id).map_or(0, |s| s.sym_ver);
            let chk_ver = checked
                .check_snapshot
                .symbols
                .get(sym_id)
                .map_or(0, |s| s.sym_ver);
            if head_ver != chk_ver {
                return true;
            }
        }

        // (b) Order-sensitive container staleness:
        //     check `order_touched` AND every ordering-sensitive container of any Phase-1-checked symbol.
        //     (b') External-imports staleness: ANY checked symbol's container whose imports or
        //     existence changed is re-analysed against HEAD.
        let mut containers_to_verify = tx.order_touched.clone();
        for sym_id in &checked.checked_set {
            if let Some(sv) = checked.overlay.symbols.get(sym_id)
                && sv.alive
            {
                containers_to_verify.insert(sv.container_id.clone());
            }
        }
        for cid in &containers_to_verify {
            let head_ctr = head_snap.containers.get(cid);
            let chk_ctr = checked.check_snapshot.containers.get(cid);
            let sensitive = head_ctr.is_some_and(|c| c.ordering_sensitive)
                || chk_ctr.is_some_and(|c| c.ordering_sensitive);
            if sensitive && head_ctr != chk_ctr {
                return true;
            }
            if head_ctr.map(|c| &c.external_imports) != chk_ctr.map(|c| &c.external_imports) {
                return true;
            }
        }

        // (c) Outgoing dependency face & order_rank staleness for BOTH written symbols AND
        //     Phase-1-checked impacted dependents (Lean 4 multi-dependency interaction guard!)
        for sym_id in &checked.checked_set {
            if let Some(sv) = checked.overlay.symbols.get(sym_id)
                && sv.alive
            {
                for dep_id in sv.resolved_deps() {
                    if all_written.contains(&dep_id) {
                        continue;
                    }
                    let head_dep = head_snap.symbols.get(&dep_id);
                    let chk_dep = checked.check_snapshot.symbols.get(&dep_id);
                    let face_eq =
                        head_dep.map(SymbolVersion::face) == chk_dep.map(SymbolVersion::face);
                    let rank_eq = head_dep.map(|d| d.order_rank) == chk_dep.map(|d| d.order_rank);
                    if !face_eq || !rank_eq {
                        return true;
                    }
                }
            }
        }

        // (d) Incoming dependent staleness at HEAD for every symbol whose face changed
        let after_head = Self::overlay(
            head_snap,
            &tx.writes,
            &checked.derived_writes,
            ops,
            &tx.order_touched,
            0,
            None,
        );
        for sym_id in &all_written {
            let old_face_head = head_snap.symbols.get(*sym_id).map(SymbolVersion::face);
            let new_face_head = after_head.symbols.get(*sym_id).map(SymbolVersion::face);
            if old_face_head != new_face_head {
                let impacted_head = adapter.impacted(&after_head, sym_id);
                let impacted_chk = adapter.impacted(&checked.overlay, sym_id);
                for dep in impacted_head {
                    if all_written.contains(&dep) {
                        continue;
                    }
                    let head_ver = head_snap.symbols.get(&dep).map_or(0, |s| s.sym_ver);
                    let chk_ver = checked
                        .check_snapshot
                        .symbols
                        .get(&dep)
                        .map_or(0, |s| s.sym_ver);
                    if head_ver != chk_ver || !impacted_chk.contains(&dep) {
                        return true;
                    }
                }
            }
        }

        // (f) Contract-peer staleness (see `store_peer_versions`).
        let patterns = peer_patterns(adapter, tx.writes.values());
        if !patterns.is_empty()
            && snapshot_peer_versions(head_snap, &patterns, &all_written)
                != snapshot_peer_versions(&checked.check_snapshot, &patterns, &all_written)
        {
            return true;
        }

        // (e) Non-written symbols residing in an `order_touched` container, or in a container
        //     whose metadata this tx rewrites, at HEAD (covers members created concurrently)
        if !tx.order_touched.is_empty() || !ops.writes.is_empty() {
            for (sym_id, sv) in head_snap.live_symbols() {
                if !all_written.contains(sym_id)
                    && (tx.order_touched.contains(&sv.container_id)
                        || ops.writes.contains_key(&sv.container_id))
                {
                    let chk_ver = checked
                        .check_snapshot
                        .symbols
                        .get(sym_id)
                        .map_or(0, |s| s.sym_ver);
                    if sv.sym_ver != chk_ver {
                        return true;
                    }
                }
            }
        }

        false
    }

    /// Execute the full two-phase commit pipeline (§5.2) with bounded retries on staleness.
    /// Automatically uses the O(k) delta-commit path on `SqliteStore` (never materializing a
    /// full 300k-symbol snapshot in RAM!) while enforcing 100% of `proofs/SACE/Commit.lean`.
    ///
    /// A transaction with nothing staged is rejected with [`CommitError::EmptyTransaction`]
    /// (`HEAD` unchanged, the tx stays open). No message / timestamp: see
    /// [`Self::commit_with_meta`].
    ///
    /// Tx survival: EVERY rejection (validation, write conflict, scope collision, container
    /// guard, exhausted retries, store error, ...) leaves the tx open with all its staged
    /// writes, container ops and base-snapshot pin intact, so the agent can fix the failing
    /// symbol (or [`Self::rebase_tx`]) and retry without re-staging. Only a successful commit
    /// or [`Self::abort`] closes the tx and releases its pin.
    pub fn commit(
        &mut self,
        store: &mut dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
    ) -> Result<Commit, CommitError> {
        self.commit_with_meta(store, adapter, tx_id, &CommitMeta::default())
    }

    /// [`Self::commit`] recording `meta` (`message`, caller-clock `timestamp_ms`) on the new
    /// commit; both are part of its content hash (see [`Commit::with_meta`]).
    ///
    /// Rejects a transaction with zero staged symbol writes, container creates / edits /
    /// deletes and order changes with [`CommitError::EmptyTransaction`] BEFORE touching the
    /// store: `HEAD` is unchanged and the tx stays open (stage something, or `abort`).
    pub fn commit_with_meta(
        &mut self,
        store: &mut dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        meta: &CommitMeta,
    ) -> Result<Commit, CommitError> {
        let empty = {
            let tx = self.tx(tx_id)?;
            tx.staged_len() == 0 && tx.order_touched.is_empty()
        };
        if empty {
            return Err(CommitError::EmptyTransaction(tx_id));
        }
        if store.supports_delta_commit() {
            return self.commit_delta_fast(store, adapter, tx_id, meta);
        }
        let mut tx = self.tx(tx_id)?.clone();
        let base_snapshot = store.get_snapshot(&tx.base_snapshot_id)?;
        // Final re-extraction of every staged body against `base + ALL staged writes`.
        tx.writes = reanalyze_writes(
            adapter,
            &base_snapshot,
            &tx.writes,
            tx.container_ops(),
            &tx.order_touched,
            &tx.contract_overrides,
        )?;
        check_unresolved_ratchet(tx.unresolved_ratchet, &base_snapshot, &tx.writes)
            .map_err(CommitError::ValidationFailed)?;
        let mut check_snapshot = base_snapshot.clone();
        let mut retries = 0u32;

        loop {
            // Phase 1: scoped validation outside the critical section
            let checked = Self::phase1_check_full(
                adapter,
                &check_snapshot,
                &tx.writes,
                &tx.order_touched,
                tx.container_ops(),
            )?;

            // Phase 2: atomic validation against current HEAD
            let head_cid = store.get_ref(&tx.target_ref)?;
            let head_commit = store.get_commit(&head_cid)?;
            let head_snap = store.get_snapshot(&head_commit.snapshot_id)?;

            // Guard 1: Write conflict against `tx.base`
            let mut conflicts = Vec::new();
            for (sym_id, sv) in &tx.writes {
                let base_ver = base_snapshot.symbols.get(sym_id).map_or(0, |s| s.sym_ver);
                let head_ver = head_snap.symbols.get(sym_id).map_or(0, |s| s.sym_ver);
                if base_ver != head_ver {
                    let absent_at_base = !base_snapshot.symbols.contains_key(sym_id);
                    if let Some(err) = Self::concurrent_create(
                        sym_id,
                        sv,
                        absent_at_base,
                        head_snap.symbols.get(sym_id),
                    ) {
                        return Err(err);
                    }
                    conflicts.push(sym_id.clone());
                }
            }
            if !conflicts.is_empty() {
                return Err(CommitError::WriteConflict(conflicts));
            }

            // Guard 2: Scope/namespace collision against live non-written symbols at HEAD
            for (sym_id, sv) in &tx.writes {
                if !sv.alive {
                    continue;
                }
                let key = sv.scope_key();
                for (other_id, other) in head_snap.live_symbols() {
                    if !tx.writes.contains_key(other_id)
                        && !checked.derived_writes.contains_key(other_id)
                        && other_id != sym_id
                        && other.scope_key() == key
                    {
                        let err = CommitError::ScopeCollision {
                            key: Box::new(key),
                            existing: other_id.clone(),
                        };
                        return Err(err);
                    }
                }
            }

            // Guard 2b: Container write / path / live-container / non-empty-delete guards
            container_guards(&tx, &FullView(&base_snapshot), &FullView(&head_snap))?;

            // Guard 3: Staleness check (all Lean 4 guards)
            if Self::is_stale(adapter, &head_snap, &tx, &checked) {
                if retries >= self.max_retries {
                    let err = CommitError::RetriesExhausted { retries };
                    return Err(err);
                }
                retries += 1;
                check_snapshot = head_snap;
                continue;
            }

            Self::check_commit_policy_with_adapter(
                store,
                &tx,
                &head_snap.snapshot_id,
                &checked.derived_writes,
                &self.policy,
                &self.caller_policy_scope,
                self.test_classifier,
                Some(adapter),
            )?;

            // Commit! Stamp new seq, build new snapshot & commit, CAS ref, release pin.
            let next_seq = head_commit.seq + 1;
            let all_written: BTreeSet<SymbolId> = tx
                .writes
                .keys()
                .chain(checked.derived_writes.keys())
                .cloned()
                .collect();

            // Pre-compute deterministic commit ID with provisional snapshot, then stamp provenance cleanly.
            let provisional_snap = Self::overlay(
                &head_snap,
                &tx.writes,
                &checked.derived_writes,
                tx.container_ops(),
                &tx.order_touched,
                next_seq,
                None,
            );
            let provisional_commit = Commit::new(
                vec![head_cid.clone()],
                provisional_snap.snapshot_id.clone(),
                tx.agent_id.clone(),
                next_seq,
                all_written.clone(),
            )
            .with_meta(meta.message.clone(), meta.timestamp_ms);
            let mut final_snap = Self::overlay(
                &head_snap,
                &tx.writes,
                &checked.derived_writes,
                tx.container_ops(),
                &tx.order_touched,
                next_seq,
                Some(&provisional_commit.commit_id),
            );
            // `Snapshot::compute_id` hashes content only (never `sym_ver` / provenance stamps), so a
            // commit that reverts `HEAD` to an earlier content (A -> B -> A) would otherwise be
            // deduplicated onto the OLD snapshot and silently resurrect its stale `sym_ver` and
            // `last_commit` stamps (an ABA hole in the write-conflict guard and merge provenance).
            // Bind the stamped snapshot to this commit, as the delta path chains on `HEAD`.
            final_snap.snapshot_id = sace_model::content_hash(&(
                "commit",
                &final_snap.snapshot_id,
                &provisional_commit.commit_id,
            ));
            let final_snap_id = store.put_snapshot(final_snap)?;
            let final_commit = Commit {
                snapshot_id: final_snap_id,
                ..provisional_commit
            };
            let final_cid = store.put_commit(final_commit.clone())?;
            store.cas_ref(&tx.target_ref, Some(&head_cid), final_cid)?;

            self.txs.remove(&tx_id);
            store.unpin(&self.pin_key(tx_id));
            return Ok(final_commit);
        }
    }

    /// True O(k) RAM / O(k) disk two-phase commit against an indexed delta `ObjectStore` (`SqliteStore`).
    /// Never calls `get_snapshot()` or `put_snapshot()` across the whole repository!
    ///
    /// A bounded retry loop over the public split API ([`reanalyze_tx_delta`],
    /// [`phase1_check_delta`], [`phase2_cas_delta`]) that `sace-server`'s pooled committer drives
    /// with Phase 1 outside its commit lock: one implementation, so the two paths never drift.
    fn commit_delta_fast(
        &mut self,
        store: &mut dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        meta: &CommitMeta,
    ) -> Result<Commit, CommitError> {
        // Final re-extraction of every staged body against `base + ALL staged writes`, over the
        // closure slice of the written containers and their current dependencies.
        let tx = reanalyze_tx_delta(store, adapter, self.tx(tx_id)?)?;
        let mut check_snap_id = tx.base_snapshot_id.clone();
        let mut retries = 0u32;
        loop {
            // Phase 1 (O(k) closure slice, outside write lock)
            let checked = phase1_check_delta(store, adapter, &tx, &check_snap_id)?;
            // Phase 2: O(k) atomic validation against current HEAD + O(k) delta commit
            match phase2_cas_delta_with_policy(
                store,
                adapter,
                &tx,
                &checked,
                meta,
                &self.caller_policy_scope,
                |_, _| Ok((self.policy.clone(), self.test_classifier)),
            ) {
                Ok(Phase2DeltaOutcome::Landed { commit, .. }) => {
                    self.txs.remove(&tx_id);
                    store.unpin(&self.pin_key(tx_id));
                    return Ok(commit);
                }
                Ok(Phase2DeltaOutcome::Stale {
                    head_snapshot_id, ..
                }) => {
                    if retries >= self.max_retries {
                        return Err(CommitError::RetriesExhausted { retries });
                    }
                    retries += 1;
                    check_snap_id = head_snapshot_id;
                }
                Err(CommitError::Store(StoreError::CasFailed { .. }))
                    if retries < self.max_retries =>
                {
                    retries += 1;
                    check_snap_id = store
                        .get_ref(&tx.target_ref)
                        .and_then(|c| store.get_commit(&c))
                        .map(|c| c.snapshot_id)?;
                }
                Err(CommitError::Store(StoreError::CasFailed { .. })) => {
                    return Err(CommitError::RetriesExhausted { retries });
                }
                Err(e) => return Err(e),
            }
        }
    }
}

/// Optional commit metadata recorded by [`CommitEngine::commit_with_meta`].
///
/// `timestamp_ms` comes from the caller's injected [`crate::Clock`] (the engine never reads the
/// wall clock); `None` fields keep the commit id identical to a metadata-less commit.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CommitMeta {
    pub message: Option<String>,
    pub timestamp_ms: Option<u64>,
}

/// Result of [`phase2_cas`]: the serialized, compiler-free half of a split two-phase commit.
#[derive(Debug, Clone)]
pub enum Phase2Outcome {
    /// The tx landed on `HEAD`. `fast_forward` is `true` when `HEAD` was still `tx.base`.
    Landed { commit: Commit, fast_forward: bool },
    /// `HEAD` moved in a way that may invalidate the Phase 1 result: re-run Phase 1 against
    /// `head_snapshot` (OUTSIDE any lock) and call [`phase2_cas`] again.
    Stale {
        head_commit: CommitId,
        head_snapshot: Snapshot,
    },
}

/// Phase 1 prelude of a split commit, runnable WITHOUT any store or commit lock: `tx` with every
/// staged body re-extracted (refs + contract) against `base_snapshot + staged`, exactly as
/// [`CommitEngine::commit_with_meta`] does before its own Phase 1. Feed the result to
/// [`CommitEngine::phase1_check_full`] and then [`phase2_cas`].
pub fn reanalyze_tx(
    adapter: &dyn LanguageAdapter,
    base_snapshot: &Snapshot,
    tx: &TxHandle,
) -> Result<TxHandle, CommitError> {
    let writes = reanalyze_writes(
        adapter,
        base_snapshot,
        &tx.writes,
        tx.container_ops(),
        &tx.order_touched,
        &tx.contract_overrides,
    )?;
    check_unresolved_ratchet(tx.unresolved_ratchet, base_snapshot, &writes)
        .map_err(CommitError::ValidationFailed)?;
    Ok(TxHandle {
        writes,
        ..tx.clone()
    })
}

/// Phase 2 ONLY (no adapter validation, no compiler): the serialized CAS half of a split
/// two-phase commit whose Phase 1 (`checked`, from [`CommitEngine::phase1_check_full`] over
/// [`reanalyze_tx`]'s writes) ran outside every lock. The caller MUST serialize calls per ref.
///
/// - `HEAD == checked.check_snapshot`: every staleness guard is vacuous, so the tx lands at once.
/// - otherwise the exact guards of [`CommitEngine::commit_with_meta`] run against `HEAD`: write
///   conflict vs `tx.base` and scope collision (`Err`), container guards (`Err`), and every
///   `proofs/SACE/Commit.lean` staleness guard via [`CommitEngine::is_stale`]
///   ([`Phase2Outcome::Stale`]: re-run Phase 1 on `HEAD`). Orthogonal txs land onto `HEAD`.
///
/// The tx's GC pin is NOT released here; its owner releases it once the tx is closed.
pub fn phase2_cas(
    store: &mut dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    tx: &TxHandle,
    base_snapshot: &Snapshot,
    checked: &CheckedTx,
    meta: &CommitMeta,
) -> Result<Phase2Outcome, CommitError> {
    let head_cid = store.get_ref(&tx.target_ref)?;
    let head_commit = store.get_commit(&head_cid)?;
    let fast_forward = head_cid == tx.base_commit;
    let head_snap = if head_commit.snapshot_id == checked.check_snapshot.snapshot_id {
        checked.check_snapshot.clone()
    } else if head_commit.snapshot_id == base_snapshot.snapshot_id {
        base_snapshot.clone()
    } else {
        store.get_snapshot(&head_commit.snapshot_id)?
    };

    // Guard 1: write conflict against `tx.base`.
    let mut conflicts = Vec::new();
    for (sym_id, sv) in &tx.writes {
        let base_ver = base_snapshot.symbols.get(sym_id).map_or(0, |s| s.sym_ver);
        let head_ver = head_snap.symbols.get(sym_id).map_or(0, |s| s.sym_ver);
        if base_ver != head_ver {
            let absent_at_base = !base_snapshot.symbols.contains_key(sym_id);
            if let Some(err) = CommitEngine::concurrent_create(
                sym_id,
                sv,
                absent_at_base,
                head_snap.symbols.get(sym_id),
            ) {
                return Err(err);
            }
            conflicts.push(sym_id.clone());
        }
    }
    if !conflicts.is_empty() {
        return Err(CommitError::WriteConflict(conflicts));
    }

    // Guard 2: scope / namespace collision against live non-written symbols at HEAD.
    for (sym_id, sv) in &tx.writes {
        if !sv.alive {
            continue;
        }
        let key = sv.scope_key();
        for (other_id, other) in head_snap.live_symbols() {
            if !tx.writes.contains_key(other_id)
                && !checked.derived_writes.contains_key(other_id)
                && other_id != sym_id
                && other.scope_key() == key
            {
                return Err(CommitError::ScopeCollision {
                    key: Box::new(key),
                    existing: other_id.clone(),
                });
            }
        }
    }

    // Guard 2b: container write / path / live-container / non-empty-delete guards.
    container_guards(tx, &FullView(base_snapshot), &FullView(&head_snap))?;

    // Guard 3: staleness (vacuous when HEAD is exactly the snapshot Phase 1 checked).
    if head_snap.snapshot_id != checked.check_snapshot.snapshot_id
        && CommitEngine::is_stale(adapter, &head_snap, tx, checked)
    {
        return Ok(Phase2Outcome::Stale {
            head_commit: head_cid,
            head_snapshot: head_snap,
        });
    }

    // Land: stamp seq, build the provenance-stamped snapshot + commit, CAS the ref.
    let next_seq = head_commit.seq + 1;
    let all_written: BTreeSet<SymbolId> = tx
        .writes
        .keys()
        .chain(checked.derived_writes.keys())
        .cloned()
        .collect();
    let provisional_snap = CommitEngine::overlay(
        &head_snap,
        &tx.writes,
        &checked.derived_writes,
        tx.container_ops(),
        &tx.order_touched,
        next_seq,
        None,
    );
    let provisional_commit = Commit::new(
        vec![head_cid.clone()],
        provisional_snap.snapshot_id.clone(),
        tx.agent_id.clone(),
        next_seq,
        all_written,
    )
    .with_meta(meta.message.clone(), meta.timestamp_ms);
    let final_snap = CommitEngine::overlay(
        &head_snap,
        &tx.writes,
        &checked.derived_writes,
        tx.container_ops(),
        &tx.order_touched,
        next_seq,
        Some(&provisional_commit.commit_id),
    );
    let final_snap_id = store.put_snapshot(final_snap)?;
    let final_commit = Commit {
        snapshot_id: final_snap_id,
        ..provisional_commit
    };
    let final_cid = store.put_commit(final_commit.clone())?;
    store.cas_ref(&tx.target_ref, Some(&head_cid), final_cid)?;
    Ok(Phase2Outcome::Landed {
        commit: final_commit,
        fast_forward,
    })
}

/// Store-only half of [`phase1_check_delta`] ([`load_check_slice_delta`]): everything Phase 1
/// reads from the store, so a caller can cut it under a short store lock and validate it on a
/// pooled compiler worker holding no lock ([`phase1_check_delta_on_slice`]).
#[derive(Debug, Clone)]
pub struct DeltaCheckSlice {
    /// Snapshot the slice was cut from (`tx.base`, or a later `HEAD` after a stale Phase 2).
    pub check_snap_id: String,
    /// Dependency-closed `O(k)` slice of `check_snap_id` (`SACE.Sync.slice_validation_equiv`).
    pub check_slice: Snapshot,
    /// Containers this tx reorders or whose metadata it rewrites: their live members are
    /// re-validated (Phase 1) and must be unchanged at `HEAD` (staleness guard (e)).
    pub member_guarded: BTreeSet<ContainerId>,
}

/// Result of [`phase1_check_delta`]: a Phase 1 validation over an `O(k)` closure slice, which
/// [`phase2_cas_delta`] checks for staleness against `HEAD` by `O(k)` point queries only.
#[derive(Debug, Clone)]
pub struct CheckedDeltaTx {
    /// Snapshot Phase 1 validated against (staleness guards are vacuous while `HEAD` is it).
    pub check_snap_id: String,
    /// The `O(k)` closure slice of `check_snap_id` Phase 1 validated.
    pub check_slice: Snapshot,
    /// Phase 1 outcome over `check_slice` (derived writes, checked set, overlay).
    pub checked: CheckedTx,
    /// See [`DeltaCheckSlice::member_guarded`].
    pub member_guarded: BTreeSet<ContainerId>,
}

/// Result of [`phase2_cas_delta`]: the serialized, compiler-free half of a split two-phase
/// commit on a delta store (`ObjectStore::supports_delta_commit`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Phase2DeltaOutcome {
    /// The tx landed on `HEAD` as an `O(k)` delta commit. `fast_forward` is `true` when `HEAD`
    /// was still `tx.base`.
    Landed { commit: Commit, fast_forward: bool },
    /// `HEAD` moved in a way that may invalidate the Phase 1 result: re-run Phase 1 against
    /// `head_snapshot_id` (OUTSIDE any lock) and call [`phase2_cas_delta`] again. Only the id:
    /// a full `Snapshot` is never materialized.
    Stale {
        head_commit: CommitId,
        head_snapshot_id: String,
    },
}

/// Store-only half of [`reanalyze_tx_delta`]: the `O(k)` closure slice (at `tx.base`) of the
/// containers `tx` touches, the containers of its written symbols' current outgoing
/// dependencies, and their contract peers. Never calls `get_snapshot`.
pub fn load_reanalysis_slice_delta(
    store: &dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    tx: &TxHandle,
) -> Result<Snapshot, CommitError> {
    let mut seeds = CommitEngine::tx_seed_containers(tx, &[]);
    let mut dep_ids: BTreeSet<SymbolId> = BTreeSet::new();
    for sv in tx.writes.values() {
        dep_ids.extend(sv.resolved_deps());
    }
    dep_ids.retain(|d| !tx.writes.contains_key(d));
    for dep in store
        .get_symbols_in_snapshot(&tx.base_snapshot_id, &dep_ids)?
        .values()
    {
        seeds.insert(dep.container_id.clone());
    }
    seeds.extend(contract_peer_seeds(
        store,
        adapter,
        &tx.base_snapshot_id,
        tx.writes.values(),
    )?);
    Ok(store.get_closure_snapshot(&tx.base_snapshot_id, &seeds)?)
}

/// Delta-store counterpart of [`reanalyze_tx`]: `tx` with every staged body re-extracted (refs +
/// contract) against `base + staged` over ONLY the `O(k)` closure slice of
/// [`load_reanalysis_slice_delta`], exactly as [`CommitEngine::commit_with_meta`] does on a
/// delta store. Feed the result to [`phase1_check_delta`] and then [`phase2_cas_delta`].
pub fn reanalyze_tx_delta(
    store: &dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    tx: &TxHandle,
) -> Result<TxHandle, CommitError> {
    let base_slice = load_reanalysis_slice_delta(store, adapter, tx)?;
    reanalyze_tx(adapter, &base_slice, tx)
}

/// Store-only half of [`phase1_check_delta`]: cut the dependency-closed `O(k)` slice of
/// `check_snap_id` that Phase 1 validates `tx` (already re-extracted by [`reanalyze_tx_delta`])
/// against. Seeds: every container `tx` writes, reorders or creates / edits / deletes, the
/// containers of the staged writes' outgoing dependencies, the old container and every reverse
/// caller of each face-changed write, contract peers, and [`disk_drift_seeds`].
pub fn load_check_slice_delta(
    store: &dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    tx: &TxHandle,
    check_snap_id: &str,
) -> Result<DeltaCheckSlice, CommitError> {
    let write_ids: BTreeSet<SymbolId> = tx.writes.keys().cloned().collect();
    let chk_written = store.get_symbols_in_snapshot(check_snap_id, &write_ids)?;
    let mut seed_ctrs = CommitEngine::tx_seed_containers(tx, &[]);
    let mut impacted_ids: BTreeSet<SymbolId> = BTreeSet::new();
    // Containers of every (re-extracted) outgoing dependency of a staged write: a newly
    // added edge may point into a container no base member references yet.
    let mut write_dep_ids: BTreeSet<SymbolId> = BTreeSet::new();
    for sv in tx.writes.values() {
        if sv.alive {
            write_dep_ids.extend(sv.resolved_deps());
        }
    }
    write_dep_ids.retain(|d| !tx.writes.contains_key(d));
    if !write_dep_ids.is_empty() {
        for dep in store
            .get_symbols_in_snapshot(check_snap_id, &write_dep_ids)?
            .values()
        {
            seed_ctrs.insert(dep.container_id.clone());
        }
    }
    for (sym_id, sv) in &tx.writes {
        let old_face = chk_written.get(sym_id).map(SymbolVersion::face);
        let new_face = Some(sv.face());
        if old_face != new_face {
            if let Some(old_sv) = chk_written.get(sym_id) {
                seed_ctrs.insert(old_sv.container_id.clone());
            }
            impacted_ids.extend(store.reverse_callers_in_snapshot(check_snap_id, sym_id)?);
        }
    }
    if !impacted_ids.is_empty() {
        let imp_syms = store.get_symbols_in_snapshot(check_snap_id, &impacted_ids)?;
        for sv in imp_syms.values() {
            seed_ctrs.insert(sv.container_id.clone());
        }
    }
    seed_ctrs.extend(contract_peer_seeds(
        store,
        adapter,
        check_snap_id,
        tx.writes.values(),
    )?);
    // Plus every container where `HEAD` differs from the on-disk checkout the adapter mirrors
    // unprojected files from (`disk_drift_seeds`).
    seed_ctrs.extend(disk_drift_seeds(store, &tx.target_ref));
    let auxiliary = adapter.validation_auxiliary_files();
    if !auxiliary.is_empty() {
        for path in store.container_paths_in_snapshot(check_snap_id)? {
            if crate::adapter::matches_validation_auxiliary_file(&path, &auxiliary) {
                seed_ctrs.extend(store.find_container_by_path_in_snapshot(check_snap_id, &path)?);
            }
        }
    }
    let check_slice = store.get_closure_snapshot(check_snap_id, &seed_ctrs)?;
    let mut member_guarded: BTreeSet<ContainerId> = tx.order_touched.clone();
    member_guarded.extend(tx.container_writes.keys().cloned());
    Ok(DeltaCheckSlice {
        check_snap_id: check_snap_id.to_string(),
        check_slice,
        member_guarded,
    })
}

/// Adapter-only half of [`phase1_check_delta`] (no store access, runnable on any worker with no
/// lock held): [`CommitEngine::phase1_check_full`] over `slice.check_slice`.
pub fn phase1_check_delta_on_slice(
    adapter: &dyn LanguageAdapter,
    tx: &TxHandle,
    slice: DeltaCheckSlice,
) -> Result<CheckedDeltaTx, CommitError> {
    let checked = CommitEngine::phase1_check_full(
        adapter,
        &slice.check_slice,
        &tx.writes,
        &tx.order_touched,
        tx.container_ops(),
    )?;
    Ok(CheckedDeltaTx {
        check_snap_id: slice.check_snap_id,
        check_slice: slice.check_slice,
        checked,
        member_guarded: slice.member_guarded,
    })
}

/// Phase 1 of a delta-native split commit (pure w.r.t. the store: reads only, runnable outside
/// every write / commit lock): scoped validation of `tx` (from [`reanalyze_tx_delta`]) over ONLY
/// the `O(k)` closure slice of `check_snap_id` plus [`disk_drift_seeds`]. Equals
/// [`load_check_slice_delta`] followed by [`phase1_check_delta_on_slice`].
pub fn phase1_check_delta(
    store: &dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    tx: &TxHandle,
    check_snap_id: &str,
) -> Result<CheckedDeltaTx, CommitError> {
    let slice = load_check_slice_delta(store, adapter, tx, check_snap_id)?;
    phase1_check_delta_on_slice(adapter, tx, slice)
}

/// Phase 2 staleness of a delta Phase 1 result against `HEAD` (`head_snap_id`, `!=` the checked
/// snapshot): every guard of `proofs/SACE/Commit.lean` via `O(k)` indexed point queries, with the
/// multi-dependency `deps(writes) ∪ deps(impacted)` CAS set of `proofs/SACE/NetworkTxServer.lean`.
fn delta_is_stale(
    store: &dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    tx: &TxHandle,
    cd: &CheckedDeltaTx,
    head_snap_id: &str,
    head_written: &BTreeMap<SymbolId, SymbolVersion>,
    all_written: &BTreeSet<SymbolId>,
) -> Result<bool, CommitError> {
    let checked = &cd.checked;
    let check_slice = &cd.check_slice;

    // (a) Derived write conflict against check_snapshot
    for sym_id in checked.derived_writes.keys() {
        let head_ver = head_written.get(sym_id).map_or(0, |s| s.sym_ver);
        let chk_ver = check_slice.symbols.get(sym_id).map_or(0, |s| s.sym_ver);
        if head_ver != chk_ver {
            return Ok(true);
        }
    }

    // (b) Order-sensitive container staleness; (b') external-imports staleness
    let mut ctrs_to_verify = tx.order_touched.clone();
    for sym_id in &checked.checked_set {
        if let Some(sv) = checked.overlay.symbols.get(sym_id)
            && sv.alive
        {
            ctrs_to_verify.insert(sv.container_id.clone());
        }
    }
    let head_ctrs = store.get_containers_in_snapshot(head_snap_id, &ctrs_to_verify)?;
    for cid in &ctrs_to_verify {
        let head_ctr = head_ctrs.get(cid);
        let chk_ctr = check_slice.containers.get(cid);
        let sensitive = head_ctr.is_some_and(|c| c.ordering_sensitive)
            || chk_ctr.is_some_and(|c| c.ordering_sensitive);
        if (sensitive && head_ctr != chk_ctr)
            || head_ctr.map(|c| &c.external_imports) != chk_ctr.map(|c| &c.external_imports)
        {
            return Ok(true);
        }
    }

    // (c) Outgoing dep face & order_rank staleness for ALL checked symbols (Lean 4 multi-dep guard!)
    let mut dep_ids: BTreeSet<SymbolId> = BTreeSet::new();
    for sym_id in &checked.checked_set {
        if let Some(sv) = checked.overlay.symbols.get(sym_id)
            && sv.alive
        {
            for d in sv.resolved_deps() {
                if !all_written.contains(&d) {
                    dep_ids.insert(d);
                }
            }
        }
    }
    let head_deps = store.get_symbols_in_snapshot(head_snap_id, &dep_ids)?;
    for dep_id in &dep_ids {
        let head_dep = head_deps.get(dep_id);
        let chk_dep = check_slice.symbols.get(dep_id);
        let face_eq = head_dep.map(SymbolVersion::face) == chk_dep.map(SymbolVersion::face);
        let rank_eq = head_dep.map(|d| d.order_rank) == chk_dep.map(|d| d.order_rank);
        if !face_eq || !rank_eq {
            return Ok(true);
        }
    }

    // (d) Incoming dependent staleness at HEAD for every symbol whose face changed
    for sym_id in all_written {
        let old_face_head = head_written.get(sym_id).map(SymbolVersion::face);
        let new_face_head = checked.overlay.symbols.get(sym_id).map(SymbolVersion::face);
        if old_face_head != new_face_head {
            let mut callers_head = store.reverse_callers_in_snapshot(head_snap_id, sym_id)?;
            callers_head.retain(|d| !all_written.contains(d));
            let head_caller_syms = store.get_symbols_in_snapshot(head_snap_id, &callers_head)?;
            for dep in &callers_head {
                let head_ver = head_caller_syms.get(dep).map_or(0, |s| s.sym_ver);
                let chk_ver = check_slice.symbols.get(dep).map_or(0, |s| s.sym_ver);
                if head_ver != chk_ver || !checked.checked_set.contains(dep) {
                    return Ok(true);
                }
            }
        }
    }

    // (e) Non-written symbols residing in `order_touched` containers, or in containers whose
    //     metadata this tx rewrites, at HEAD
    for cid in &cd.member_guarded {
        for sv in store.container_members_in_snapshot(head_snap_id, cid)? {
            if !all_written.contains(&sv.symbol_id) {
                let chk_ver = check_slice
                    .symbols
                    .get(&sv.symbol_id)
                    .map_or(0, |s| s.sym_ver);
                if sv.sym_ver != chk_ver {
                    return Ok(true);
                }
            }
        }
    }

    // (f) Contract-peer staleness: the live peers of every contract a write binds to (found by
    //     body grep, since they may share no edge with this tx) unchanged.
    let patterns = peer_patterns(adapter, tx.writes.values());
    Ok(!patterns.is_empty()
        && store_peer_versions(store, &cd.check_snap_id, &patterns, all_written)?
            != store_peer_versions(store, head_snap_id, &patterns, all_written)?)
}

/// Phase 2 ONLY of a delta-native split commit (no adapter validation, no compiler, `O(k)` RAM
/// and `O(k)` bytes written): the serialized CAS half whose Phase 1 (`checked_delta`, from
/// [`phase1_check_delta`] over [`reanalyze_tx_delta`]'s writes) ran outside every lock. The
/// caller MUST serialize calls per ref. Shared verbatim with [`CommitEngine::commit_with_meta`]'s
/// delta path, so the two can never drift.
///
/// - Write conflict vs `tx.base` (incl. a concurrent same-scope create) and scope collision at
///   `HEAD` (`find_scope_collision_in_snapshot`): `Err`.
/// - Container write / path / live-container / non-empty-delete guards: `Err`.
/// - Every staleness guard (a)-(f) via `O(k)` point queries against `HEAD` (vacuous while `HEAD`
///   is `checked_delta.check_snap_id`): [`Phase2DeltaOutcome::Stale`] (re-run Phase 1 on `HEAD`).
/// - Otherwise stamps `next_seq` and lands ONLY the `k` changed symbols / containers through
///   `ObjectStore::commit_delta_full` (a lost ref race is `Err(Store(CasFailed))`).
///
/// The tx's GC pin is NOT released here; its owner releases it once the tx is closed.
pub fn phase2_cas_delta(
    store: &mut dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    tx: &TxHandle,
    checked_delta: &CheckedDeltaTx,
    meta: &CommitMeta,
) -> Result<Phase2DeltaOutcome, CommitError> {
    phase2_cas_delta_with_policy(
        store,
        adapter,
        tx,
        checked_delta,
        meta,
        &sace_model::CallerPolicyScope::unrestricted_admin(),
        |_, _| {
            Ok((
                sace_model::RepoPolicy::default(),
                crate::policy::no_test_classification,
            ))
        },
    )
}

/// Where `create_symbol` puts a new symbol in its container's projection order.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum SymbolPlacement {
    /// Append after every live member (the default).
    #[default]
    End,
    /// Immediately before this live member of the target container.
    Before(SymbolId),
    /// Immediately after this live member of the target container.
    After(SymbolId),
}

impl SymbolPlacement {
    /// Placement from the optional `before_symbol_id` / `after_symbol_id` tool parameters.
    ///
    /// # Errors
    /// [`CommitError::InvalidPlacement`] when both anchors are set.
    pub fn from_anchors(before: Option<&str>, after: Option<&str>) -> Result<Self, CommitError> {
        match (before, after) {
            (Some(b), Some(a)) => Err(CommitError::InvalidPlacement(format!(
                "set at most one of before_symbol_id (`{b}`) and after_symbol_id (`{a}`)"
            ))),
            (Some(b), None) => Ok(Self::Before(b.to_string())),
            (None, Some(a)) => Ok(Self::After(a.to_string())),
            (None, None) => Ok(Self::End),
        }
    }
}

/// `order_rank` of a symbol placed next to `anchor` (a live member of `container_id`) plus the
/// re-ranked siblings that must follow it, given the container's live `members` at
/// `tx.base + staged`.
///
/// Members are taken in projection order `(order_rank, symbol_id)`. The new rank is
/// `anchor + 1` after the anchor, and `max(predecessor + 1, anchor)` before it; then each
/// following member is bumped to `previous + 1` only while it would not sort after its
/// predecessor. Ranks only ever grow by small `+ 1` steps from an existing rank, so the high bits
/// an adapter packs into `order_rank` (the Rust adapter's import-slot / trailing-import counts)
/// are inherited from the anchor and never disturbed, and members before the slot keep theirs.
/// Each bumped sibling is a clone of its staged-or-base version with only `order_rank` changed.
///
/// # Errors
/// [`CommitError::InvalidPlacement`] when `anchor` is not a live member of `container_id`.
pub fn placement_ranks(
    members: &BTreeMap<SymbolId, SymbolVersion>,
    container_id: &str,
    anchor: &str,
    after: bool,
) -> Result<(u64, Vec<SymbolVersion>), CommitError> {
    placement_ranks_with_candidate(members, container_id, anchor, after, None)
}

fn placement_ranks_with_candidate(
    members: &BTreeMap<SymbolId, SymbolVersion>,
    container_id: &str,
    anchor: &str,
    after: bool,
    candidate: Option<u64>,
) -> Result<(u64, Vec<SymbolVersion>), CommitError> {
    let mut order: Vec<&SymbolVersion> = members.values().collect();
    order.sort_by(|a, b| (a.order_rank, &a.symbol_id).cmp(&(b.order_rank, &b.symbol_id)));
    let Some(pos) = order.iter().position(|sv| sv.symbol_id == anchor) else {
        return Err(CommitError::InvalidPlacement(format!(
            "anchor `{anchor}` is not a live symbol of container `{container_id}`"
        )));
    };
    let slot = pos + usize::from(after);
    let predecessor = slot.checked_sub(1).and_then(|i| order.get(i));
    if let Some(rank) = candidate
        && predecessor.is_none_or(|sv| sv.order_rank < rank)
        && order.get(slot).is_none_or(|sv| rank < sv.order_rank)
    {
        return Ok((rank, Vec::new()));
    }
    let anchor_rank = members.get(anchor).map_or(0, |sv| sv.order_rank);
    let (rank, first_follower) = if after {
        (anchor_rank.saturating_add(1), pos + 1)
    } else {
        let floor = pos
            .checked_sub(1)
            .and_then(|i| order.get(i))
            .map_or(anchor_rank, |p| p.order_rank.saturating_add(1));
        (floor.max(anchor_rank), pos)
    };
    let mut previous = rank;
    let mut bumped = Vec::new();
    for sv in order.iter().skip(first_follower) {
        if sv.order_rank > previous {
            break;
        }
        let mut next = (*sv).clone();
        next.order_rank = previous.saturating_add(1);
        next.rehash();
        previous = next.order_rank;
        bumped.push(next);
    }
    Ok((rank, bumped))
}

impl CommitEngine {
    /// [`Self::stage_create_symbol`] at an explicit [`SymbolPlacement`].
    ///
    /// `End` is exactly [`Self::stage_create_symbol`] (the caller's `order_rank`, usually
    /// [`Self::next_order_rank`], is kept). `Before` / `After` require the anchor to be a live
    /// member of the target container at `tx.base + staged`; the new symbol's `order_rank` and the
    /// re-ranked followers come from [`placement_ranks`], the followers are staged as rank-only
    /// writes (refs, contract and contract overrides untouched) and the container is marked
    /// order-touched. All-or-nothing: on any error the tx's staged writes and order-touched set
    /// are restored, so no stray re-rank survives a rejected create.
    ///
    /// # Errors
    /// Every error of [`Self::stage_create_symbol`], plus `ContainerNotFound` for a dead target
    /// container and `InvalidPlacement` for an anchor that is not a live member of it.
    pub fn stage_create_symbol_placed(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        symbol: SymbolVersion,
        contract_override: Option<Contract>,
        placement: &SymbolPlacement,
    ) -> Result<Vec<Diagnostic>, CommitError> {
        self.stage_create_symbol_with_order(
            store,
            adapter,
            tx_id,
            symbol,
            contract_override,
            (placement, None),
        )
    }

    /// Use the imported rank for the new symbol when it fits strictly between its neighbors.
    /// Otherwise use the ordinary placement plan, including any bumps it requires.
    ///
    /// # Errors
    /// See [`Self::stage_create_symbol_placed`].
    pub fn stage_create_symbol_with_order(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: TxId,
        mut symbol: SymbolVersion,
        contract_override: Option<Contract>,
        order: (&SymbolPlacement, Option<u64>),
    ) -> Result<Vec<Diagnostic>, CommitError> {
        let (placement, canonical) = order;
        let (anchor, after) = match placement {
            SymbolPlacement::End => {
                return self.stage_create_symbol(store, adapter, tx_id, symbol, contract_override);
            }
            SymbolPlacement::Before(a) => (a.as_str(), false),
            SymbolPlacement::After(a) => (a.as_str(), true),
        };
        let tx = self.tx(tx_id)?;
        let cid = symbol.container_id.clone();
        if Self::staged_container(store, tx, &cid)?.is_none() {
            return Err(CommitError::ContainerNotFound(cid));
        }
        let members = Self::staged_live_members(store, tx, &cid)?;
        let (rank, bumped) =
            placement_ranks_with_candidate(&members, &cid, anchor, after, canonical)?;
        let extra = bumped
            .iter()
            .filter(|sv| !tx.writes.contains_key(&sv.symbol_id))
            .count()
            + usize::from(!tx.writes.contains_key(&symbol.symbol_id));
        self.check_stage_limit(tx, extra)?;
        let saved_writes = tx.writes.clone();
        let saved_order = tx.order_touched.clone();
        {
            let tx = self
                .txs
                .get_mut(&tx_id)
                .ok_or(CommitError::TxNotFound(tx_id))?;
            for sv in bumped {
                tx.writes.insert(sv.symbol_id.clone(), sv);
            }
            tx.order_touched.insert(cid);
        }
        symbol.order_rank = rank;
        let res = self.stage_create_symbol(store, adapter, tx_id, symbol, contract_override);
        if res.is_err()
            && let Some(tx) = self.txs.get_mut(&tx_id)
        {
            tx.writes = saved_writes;
            tx.order_touched = saved_order;
        }
        res
    }
}

impl CommitEngine {
    /// Ids of the open transactions targeting `ref_name` (ascending). `delete_branch` refuses a
    /// ref while any exists, so no open tx is left pinned to a ref that no longer exists.
    pub fn open_txs_on_ref(&self, ref_name: &str) -> Vec<TxId> {
        self.txs
            .values()
            .filter(|tx| tx.target_ref == ref_name)
            .map(|tx| tx.tx_id)
            .collect()
    }

    /// Guarded ref deletion (issue #256), the ONLY way a host deletes a branch: refuses
    /// [`PROTECTED_REF`] (`mainExists`) and any ref an open transaction of this engine targets
    /// (`openTxTargetRefExists`), then drops the ref so `gc_sweep` may reclaim snapshots only it
    /// reached (`proofs/SACE/GC.lean`). Returns the deleted ref's head commit.
    ///
    /// # Errors
    /// [`CommitError::ProtectedRef`], [`CommitError::RefInUse`], or the store's error
    /// (`RefNotFound` for a missing ref).
    pub fn delete_ref(
        &self,
        store: &mut dyn ObjectStore,
        ref_name: &str,
    ) -> Result<CommitId, CommitError> {
        if ref_name == PROTECTED_REF {
            return Err(CommitError::ProtectedRef(ref_name.to_string()));
        }
        let tx_ids = self.open_txs_on_ref(ref_name);
        if !tx_ids.is_empty() {
            return Err(CommitError::RefInUse {
                ref_name: ref_name.to_string(),
                tx_ids,
            });
        }
        Ok(store.delete_ref(ref_name)?)
    }
}

/// Reconcile changes that are rank-only (or analysis-only) on either side before a rebase
/// (issue #63). Returns the ids it reconciled; they are never conflicts.
///
/// [`CommitEngine::stage_create_symbol_placed`] re-ranks the followers of a mid-container
/// insertion by staging full clones of their records with only `order_rank` changed. A record is
/// "the same but for rank" as another when [`same_record_but_rank`] holds.
///
/// - **This tx only re-ranked it** (no explicit contract override, staged record the same as the
///   old base's but for rank): re-staging the stale clone would silently revert a concurrent
///   `HEAD` edit (or resurrect a concurrent delete / move). The write is replaced by `HEAD`'s
///   record, or dropped when `HEAD` no longer has it live in the same container.
/// - **`HEAD` only re-ranked or re-analysed it** (`HEAD`'s record is the old base's but for rank,
///   refs and hashes, with the same contract: a concurrent mid-container insert, or a concurrent
///   `update_container_imports` re-staging its refs) while this tx really edited it: the tx's
///   edit is kept (its refs are re-resolved against the new base by the caller).
///
/// The rank in both cases is [`merged_rank`]. Anything else that changed on both sides is left
/// for the caller to report as a conflict.
fn carry_head_through_rank_only_writes(
    writes: &mut BTreeMap<SymbolId, SymbolVersion>,
    overrides: &BTreeMap<SymbolId, Contract>,
    old_syms: &BTreeMap<SymbolId, SymbolVersion>,
    head_syms: &BTreeMap<SymbolId, SymbolVersion>,
) -> BTreeSet<SymbolId> {
    let mut reconciled = BTreeSet::new();
    let ids: Vec<SymbolId> = writes.keys().cloned().collect();
    for sid in ids {
        let (Some(old), Some(staged)) = (old_syms.get(&sid), writes.get(&sid)) else {
            continue;
        };
        let head = head_syms.get(&sid);
        if !overrides.contains_key(&sid) && same_record_but_rank(staged, old) {
            match head {
                Some(head) if head.alive && head.container_id == old.container_id => {
                    let mut next = head.clone();
                    next.order_rank =
                        merged_rank(old.order_rank, staged.order_rank, head.order_rank);
                    next.rehash();
                    writes.insert(sid.clone(), next);
                }
                _ => {
                    writes.remove(&sid);
                }
            }
            reconciled.insert(sid);
        } else if let Some(head) = head
            && head.contract == old.contract
            && same_record_but_rank(head, old)
        {
            let mut next = staged.clone();
            next.order_rank = merged_rank(old.order_rank, staged.order_rank, head.order_rank);
            next.rehash();
            writes.insert(sid.clone(), next);
            reconciled.insert(sid);
        }
    }
    reconciled
}

/// `a` and `b` agree on everything but `order_rank` and analysis output (refs, contract, hashes,
/// provenance): `alive`, `body`, `doc`, `language`, `kind`, `display_name`, `namespace`,
/// `container_id`, `parent_id` and `visibility` (issue #63 rank-only detection).
pub(crate) fn same_record_but_rank(a: &SymbolVersion, b: &SymbolVersion) -> bool {
    a.alive == b.alive
        && a.body == b.body
        && a.doc == b.doc
        && a.language == b.language
        && a.kind == b.kind
        && a.display_name == b.display_name
        && a.namespace == b.namespace
        && a.container_id == b.container_id
        && a.parent_id == b.parent_id
        && a.visibility == b.visibility
}

/// 3-way merge of one symbol's `order_rank` (issue #63): the side that moved it wins, and when
/// both moved it the later position (`max`) wins, matching [`placement_ranks`]' grow-only bumps.
fn merged_rank(old: u64, staged: u64, head: u64) -> u64 {
    if head == old {
        staged
    } else if staged == old {
        head
    } else {
        staged.max(head)
    }
}

/// Host-supplied transaction ids and crash recovery (Model 25, `models/durable_tx_restart.qnt`,
/// `proofs/SACE/DurableTxRestart.lean`): a host that keeps its own crash-durable, monotonic
/// `tx_id` sequence and a durable copy of every open tx makes this engine issue exactly those ids
/// ([`Self::begin_tx_with_id`]) and re-open its txs after a restart ([`Self::hydrate_tx`]). An
/// id that is still open is never handed out twice.
impl CommitEngine {
    /// The id the next [`Self::begin_tx`] tries first (ids still open are skipped).
    pub fn next_tx_id(&self) -> TxId {
        self.next_tx_id
    }

    /// Make the next [`Self::begin_tx`] try exactly `tx_id` first (e.g. an id a host allocated
    /// from its crash-durable sequence and is about to hand to a tool-level `begin_tx`). An id
    /// that is still open is still skipped, so the caller must compare the id it got.
    pub fn reserve_next_tx_id(&mut self, tx_id: TxId) {
        self.next_tx_id = tx_id;
    }

    /// [`Self::begin_tx`] under the explicitly supplied `tx_id` (e.g. allocated from a host's
    /// crash-durable sequence). Refused, with nothing changed, when `tx_id` is still open. On
    /// success the internal counter ends past both its old value and `tx_id`.
    pub fn begin_tx_with_id(
        &mut self,
        store: &mut dyn ObjectStore,
        tx_id: TxId,
        agent_id: impl Into<AgentId>,
        target_ref: impl Into<RefName>,
    ) -> Result<TxId, CommitError> {
        if self.txs.contains_key(&tx_id) {
            return Err(Self::id_in_use(tx_id));
        }
        let saved = self.next_tx_id;
        self.next_tx_id = tx_id;
        match self.begin_tx(store, agent_id, target_ref) {
            Ok(id) => {
                self.next_tx_id = saved.max(id.saturating_add(1));
                Ok(id)
            }
            Err(e) => {
                self.next_tx_id = saved;
                Err(e)
            }
        }
    }

    /// Re-open `tx` under its own `tx_id` (a durable copy written while it was open, read back
    /// after a crash): its base snapshot is pinned BEFORE the tx becomes visible (GC safety, as
    /// in [`Self::begin_tx`]), an id that is already open is refused, and the counter moves past
    /// the id so no later [`Self::begin_tx`] can reuse it.
    pub fn hydrate_tx(
        &mut self,
        store: &mut dyn ObjectStore,
        tx: TxHandle,
    ) -> Result<TxId, CommitError> {
        let tx_id = tx.tx_id;
        if self.txs.contains_key(&tx_id) {
            return Err(Self::id_in_use(tx_id));
        }
        store.pin_snapshot(&self.pin_key(tx_id), tx.base_snapshot_id.clone())?;
        self.next_tx_id = self.next_tx_id.max(tx_id.saturating_add(1));
        self.txs.insert(tx_id, tx);
        Ok(tx_id)
    }

    fn id_in_use(tx_id: TxId) -> CommitError {
        CommitError::Store(StoreError::Backend(format!(
            "transaction id {tx_id} is already open"
        )))
    }
}

/// Lands a split commit with policy read from the same snapshot used for CAS.
///
/// # Errors
/// Returns any commit error, including policy load failures and policy denials.
pub fn phase2_cas_delta_with_policy(
    store: &mut dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    tx: &TxHandle,
    checked_delta: &CheckedDeltaTx,
    meta: &CommitMeta,
    caller: &sace_model::CallerPolicyScope,
    load_policy: impl FnOnce(
        &dyn ObjectStore,
        &str,
    ) -> Result<
        (sace_model::RepoPolicy, crate::policy::TestClassifier),
        CommitError,
    >,
) -> Result<Phase2DeltaOutcome, CommitError> {
    let checked = &checked_delta.checked;
    let ops = tx.container_ops();
    let write_ids: BTreeSet<SymbolId> = tx.writes.keys().cloned().collect();
    let base_written = store.get_symbols_in_snapshot(&tx.base_snapshot_id, &write_ids)?;

    let head_cid = store.get_ref(&tx.target_ref)?;
    let head_commit = store.get_commit(&head_cid)?;
    let head_snap_id = head_commit.snapshot_id.clone();
    let fast_forward = head_cid == tx.base_commit;

    let all_written: BTreeSet<SymbolId> = tx
        .writes
        .keys()
        .chain(checked.derived_writes.keys())
        .cloned()
        .collect();

    // Guard 1: Write conflict against `tx.base`
    let head_written = store.get_symbols_in_snapshot(&head_snap_id, &all_written)?;
    let mut conflicts = Vec::new();
    for (sym_id, sv) in &tx.writes {
        let base_ver = base_written.get(sym_id).map_or(0, |s| s.sym_ver);
        let head_ver = head_written.get(sym_id).map_or(0, |s| s.sym_ver);
        if base_ver != head_ver {
            let absent_at_base = !base_written.contains_key(sym_id);
            if let Some(err) = CommitEngine::concurrent_create(
                sym_id,
                sv,
                absent_at_base,
                head_written.get(sym_id),
            ) {
                return Err(err);
            }
            conflicts.push(sym_id.clone());
        }
    }
    if !conflicts.is_empty() {
        return Err(CommitError::WriteConflict(conflicts));
    }

    // Guard 2: O(1) indexed scope/namespace collision check at HEAD
    for sv in tx.writes.values() {
        if !sv.alive {
            continue;
        }
        let key = sv.scope_key();
        if let Some(existing) =
            store.find_scope_collision_in_snapshot(&head_snap_id, &key, &all_written)?
        {
            return Err(CommitError::ScopeCollision {
                key: Box::new(key),
                existing,
            });
        }
    }

    // Guard 2b: O(k) indexed container write / path / live-container / non-empty guards
    container_guards(
        tx,
        &StoreView {
            store: &*store,
            snapshot_id: &tx.base_snapshot_id,
        },
        &StoreView {
            store: &*store,
            snapshot_id: &head_snap_id,
        },
    )?;

    // Guard 3: O(k) staleness check (all Lean 4 guards; vacuous while HEAD is the checked snapshot)
    if head_snap_id != checked_delta.check_snap_id
        && delta_is_stale(
            &*store,
            adapter,
            tx,
            checked_delta,
            &head_snap_id,
            &head_written,
            &all_written,
        )?
    {
        return Ok(Phase2DeltaOutcome::Stale {
            head_commit: head_cid,
            head_snapshot_id: head_snap_id,
        });
    }

    let (policy, classify) = load_policy(store, &head_snap_id)?;
    CommitEngine::check_commit_policy_with_adapter(
        store,
        tx,
        &head_snap_id,
        &checked.derived_writes,
        &policy,
        caller,
        classify,
        Some(adapter),
    )?;

    // O(k) Atomic Delta Commit! Build ONLY the `k` modified symbols & containers.
    let next_seq = head_commit.seq + 1;
    let mut delta_syms: BTreeMap<SymbolId, SymbolVersion> = BTreeMap::new();
    for (id, sv) in &checked.derived_writes {
        let mut copy = sv.clone();
        copy.sym_ver = next_seq;
        copy.rehash();
        delta_syms.insert(id.clone(), copy);
    }
    for (id, sv) in &tx.writes {
        let mut copy = sv.clone();
        copy.sym_ver = next_seq;
        copy.rehash();
        delta_syms.insert(id.clone(), copy);
    }

    // Every container whose record may change: order-touched, container ops, and the old
    // and new container of every written symbol (members reconciliation).
    let mut ctr_ids: BTreeSet<ContainerId> = tx.order_touched.clone();
    ctr_ids.extend(ops.writes.keys().cloned());
    for (id, sv) in &delta_syms {
        ctr_ids.insert(sv.container_id.clone());
        if let Some(prev) = head_written.get(id) {
            ctr_ids.insert(prev.container_id.clone());
        }
    }
    for cid in ops.deleted {
        ctr_ids.remove(cid);
    }
    let head_ctrs = store.get_containers_in_snapshot(&head_snap_id, &ctr_ids)?;
    let mut next_ctrs = head_ctrs.clone();
    apply_container_writes(&mut next_ctrs, ops, &tx.order_touched, next_seq);
    for cid in &tx.order_touched {
        if let Some(ctr) = next_ctrs.get_mut(cid) {
            ctr.order_ver = next_seq;
            ctr.rehash();
        }
    }
    reconcile_members(&mut next_ctrs, &head_written, delta_syms.values());
    let delta_ctrs: BTreeMap<ContainerId, Container> = next_ctrs
        .into_iter()
        .filter(|(cid, c)| {
            tx.order_touched.contains(cid)
                || head_ctrs
                    .get(cid)
                    .is_none_or(|h| h.container_hash != c.container_hash)
        })
        .collect();
    let deleted_vec: Vec<&ContainerId> = ops.deleted.iter().collect();

    // Deterministic delta snapshot_id (depends ONLY on parent_snapshot_id + delta hashes;
    // byte-identical to the pre-authoring encoding when no container is deleted).
    let delta_snap_id = |sym_roots: &[(&String, &String)], ctr_roots: &[(&String, &String)]| {
        if deleted_vec.is_empty() {
            sace_model::content_hash(&("delta", &head_snap_id, sym_roots, ctr_roots))
        } else {
            sace_model::content_hash(&("delta", &head_snap_id, sym_roots, ctr_roots, &deleted_vec))
        }
    };
    let sym_roots: Vec<(&String, &String)> = delta_syms
        .iter()
        .map(|(id, sv)| (id, &sv.version_hash))
        .collect();
    let ctr_roots: Vec<(&String, &String)> = delta_ctrs
        .iter()
        .map(|(id, c)| (id, &c.container_hash))
        .collect();
    let prov_snap_id = delta_snap_id(&sym_roots, &ctr_roots);

    let prov_commit = Commit::new(
        vec![head_cid.clone()],
        prov_snap_id,
        tx.agent_id.clone(),
        next_seq,
        all_written,
    )
    .with_meta(meta.message.clone(), meta.timestamp_ms);

    // Stamp causal provenance (`body_commit`, `meta_commit`, `last_commit`) on ONLY the `k` symbols
    for (id, copy) in &mut delta_syms {
        let prev = head_written.get(id);
        // Layout (`order_rank`) is not body content (issue #280, see `apply_overlay`).
        let body_changed =
            prev.is_none_or(|p| p.body_hash != copy.body_hash || p.contract != copy.contract);
        let meta_changed = prev.is_none_or(|p| {
            p.display_name != copy.display_name
                || p.namespace != copy.namespace
                || p.container_id != copy.container_id
                || p.parent_id != copy.parent_id
                || p.alive != copy.alive
                || p.visibility != copy.visibility
        });
        if body_changed {
            copy.body_commit.clone_from(&prov_commit.commit_id);
        }
        if meta_changed {
            copy.meta_commit.clone_from(&prov_commit.commit_id);
        }
        copy.last_commit.clone_from(&prov_commit.commit_id);
        copy.rehash();
    }

    let final_sym_roots: Vec<(&String, &String)> = delta_syms
        .iter()
        .map(|(id, sv)| (id, &sv.version_hash))
        .collect();
    let final_snap_id = delta_snap_id(&final_sym_roots, &ctr_roots);

    let final_commit = Commit {
        snapshot_id: final_snap_id.clone(),
        ..prov_commit
    };

    store.commit_delta_full(DeltaCommit {
        ref_name: &tx.target_ref,
        expected_parent_commit: &head_cid,
        parent_snapshot_id: &head_snap_id,
        new_snapshot_id: &final_snap_id,
        commit: &final_commit,
        delta_symbols: &delta_syms,
        delta_containers: &delta_ctrs,
        deleted_containers: ops.deleted,
    })?;
    Ok(Phase2DeltaOutcome::Landed {
        commit: final_commit,
        fast_forward,
    })
}
