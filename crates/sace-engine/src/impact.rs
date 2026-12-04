//! Runner-neutral reverse impact traversal over snapshot and staged graph edges.

use crate::commit::TxHandle;
use crate::store::{ObjectStore, StoreError};
use sace_model::{Container, ContainerId, EdgeKind, SymbolId, SymbolVersion};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// BFS safety cap: beyond this many visited symbols the plan falls back to the full suite.
pub const MAX_IMPACT_VISITED: usize = 20_000;

/// At most this many distinct visited names are checked against unresolved edges; beyond it
/// (on an adapter that reports unresolved edges) the plan falls back to the full suite.
pub const MAX_COVERAGE_NAMES: usize = 512;

/// Hits per marker when probing whether a snapshot holds any test symbol at all.
const TEST_PROBE_LIMIT: usize = 64;

/// One test symbol reverse-reachable from the seeds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImpactedTest {
    pub symbol_id: SymbolId,
    pub name: String,
    pub kind: String,
    pub language: String,
    pub container_id: ContainerId,
    pub path: String,
    /// Names of runnable tests represented by this symbol, in the file at `path`.
    pub test_names: Vec<String>,
    /// Reverse-edge hops from the nearest seed (0 = the seed itself is a test).
    pub depth: usize,
}

/// Result of [`find_impacted_tests`].
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ImpactTestPlan {
    /// Reachable tests, sorted by `(path, name, symbol_id)`.
    pub tests: Vec<ImpactedTest>,
    pub visited_symbols: usize,
    /// `true`: selection is not provably sound, run the FULL suite (see `fallback_reason`).
    pub fallback_to_full: bool,
    pub fallback_reason: Option<String>,
}

/// Test identity and coverage knowledge supplied by the calling layer.
pub trait ImpactPolicy {
    fn test_names(&self, symbol: &SymbolVersion, path: &str) -> Option<Vec<String>>;
    fn opaque_expansion(&self, symbol: &SymbolVersion, is_test: bool) -> bool;
    fn global_input(&self, path: &str) -> bool;
    fn test_path(&self, path: &str) -> bool;
    /// Body substrings probed for test symbols when the walk reached none (typically the
    /// adapter's [`crate::LanguageAdapter::test_probe_markers`]).
    fn probe_markers(&self) -> Vec<String>;
    fn structural_types<'a>(&self, symbol: &'a SymbolVersion) -> Vec<&'a str>;
    /// The scope (e.g. a package) other code units could reach `symbol` from, or `None` when it
    /// is private to its own unit.
    fn external_scope<'a>(&self, symbol: &SymbolVersion, path: &'a str) -> Option<&'a str>;
    /// `Some(reason)` when callers of the `scopes` symbols (scope -> visited symbols with that
    /// [`Self::external_scope`]) may hide outside the graph; `visited` holds every symbol the
    /// walk reached.
    fn external_gap(
        &self,
        store: &dyn ObjectStore,
        snapshot: &str,
        scopes: &BTreeMap<String, Vec<SymbolVersion>>,
        visited: &BTreeSet<SymbolId>,
    ) -> Result<Option<String>, StoreError>;
}

/// Staged state layered over the base snapshot (empty for a committed snapshot).
struct Overlay<'a> {
    symbols: &'a BTreeMap<SymbolId, SymbolVersion>,
    containers: &'a BTreeMap<ContainerId, Container>,
    deleted: &'a BTreeSet<ContainerId>,
}

/// Impacted tests of an edit at committed snapshot `snapshot_id`: `seed_symbols` plus every
/// live member of `seed_containers` (containers whose imports / metadata changed).
pub fn find_impacted_tests(
    store: &dyn ObjectStore,
    snapshot_id: &str,
    seed_symbols: &BTreeSet<SymbolId>,
    seed_containers: &BTreeSet<ContainerId>,
    policy: &dyn ImpactPolicy,
) -> Result<ImpactTestPlan, StoreError> {
    let (symbols, containers, deleted) = (BTreeMap::new(), BTreeMap::new(), BTreeSet::new());
    let overlay = Overlay {
        symbols: &symbols,
        containers: &containers,
        deleted: &deleted,
    };
    plan(
        store,
        snapshot_id,
        &overlay,
        seed_symbols,
        seed_containers,
        policy,
    )
}

/// Impacted tests of an OPEN transaction: seeds are every staged symbol write (create, edit,
/// delete) plus `extra_seeds`, and every container whose imports / metadata the tx changed or
/// deleted; edges are those of `tx.base` plus the staged versions.
pub fn find_impacted_tests_in_tx(
    store: &dyn ObjectStore,
    tx: &TxHandle,
    extra_seeds: &BTreeSet<SymbolId>,
    policy: &dyn ImpactPolicy,
) -> Result<ImpactTestPlan, StoreError> {
    let mut seeds: BTreeSet<SymbolId> = tx.writes.keys().cloned().collect();
    seeds.extend(extra_seeds.iter().cloned());
    let mut seed_containers: BTreeSet<ContainerId> = tx.container_writes.keys().cloned().collect();
    seed_containers.extend(tx.deleted_containers.iter().cloned());
    let overlay = Overlay {
        symbols: &tx.writes,
        containers: &tx.container_writes,
        deleted: &tx.deleted_containers,
    };
    plan(
        store,
        &tx.base_snapshot_id,
        &overlay,
        &seeds,
        &seed_containers,
        policy,
    )
}

fn depends_on(sv: &SymbolVersion, target: &str) -> bool {
    sv.parent_id.as_deref() == Some(target)
        || sv
            .refs
            .iter()
            .any(|e| e.to == target && e.kind != EdgeKind::Unresolved)
}

/// Mutable BFS state shared by the plan's helpers.
struct Walk<'a> {
    store: &'a dyn ObjectStore,
    snapshot_id: &'a str,
    overlay: &'a Overlay<'a>,
    paths: BTreeMap<ContainerId, String>,
    policy: &'a dyn ImpactPolicy,
    /// Directive declarers of the snapshot, loaded on the first expansion.
    directives: std::cell::OnceCell<crate::graph_audit::DirectiveIndex>,
}

impl Walk<'_> {
    /// Current versions (overlay first) of `ids`.
    fn versions(
        &self,
        ids: &BTreeSet<SymbolId>,
    ) -> Result<BTreeMap<SymbolId, SymbolVersion>, StoreError> {
        let missing: BTreeSet<SymbolId> = ids
            .iter()
            .filter(|id| !self.overlay.symbols.contains_key(*id))
            .cloned()
            .collect();
        let mut out = self
            .store
            .get_symbols_in_snapshot(self.snapshot_id, &missing)?;
        for id in ids {
            if let Some(sv) = self.overlay.symbols.get(id) {
                out.insert(id.clone(), sv.clone());
            }
        }
        Ok(out)
    }

    /// Fill `paths` for `ids` (overlay containers first).
    fn load_paths(&mut self, ids: &BTreeSet<ContainerId>) -> Result<(), StoreError> {
        let missing: BTreeSet<ContainerId> = ids
            .iter()
            .filter(|id| !self.paths.contains_key(*id))
            .cloned()
            .collect();
        if missing.is_empty() {
            return Ok(());
        }
        for (cid, c) in self
            .store
            .get_containers_in_snapshot(self.snapshot_id, &missing)?
        {
            self.paths.insert(cid, c.path_meta);
        }
        for cid in &missing {
            if let Some(c) = self.overlay.containers.get(cid) {
                self.paths.insert(cid.clone(), c.path_meta.clone());
            }
        }
        Ok(())
    }

    fn path(&self, cid: &str) -> &str {
        self.paths.get(cid).map_or("", String::as_str)
    }

    /// Reverse neighbours of `sv`: resolved callers / children at base and in the overlay, its
    /// structural parent, and any types supplied by the selection policy.
    fn neighbours(
        &self,
        sv: &SymbolVersion,
        base: Option<&SymbolVersion>,
    ) -> Result<BTreeSet<SymbolId>, StoreError> {
        let id = sv.symbol_id.as_str();
        let mut out = self
            .store
            .reverse_callers_in_snapshot(self.snapshot_id, id)?;
        // Observed-runtime and directive-declared callers (issue #39): not static edges, but a
        // test that reached `sv` at runtime is impacted by it.
        out.extend(crate::graph_audit::runtime_callers(
            self.store,
            self.snapshot_id,
            id,
        )?);
        if self.directives.get().is_none() {
            let index = crate::graph_audit::DirectiveIndex::load(self.store, self.snapshot_id)?;
            let _ = self.directives.set(index);
        }
        if let Some(index) = self.directives.get() {
            out.extend(index.callers_of(sv));
        }
        out.extend(
            self.overlay
                .symbols
                .values()
                .filter(|o| o.alive && depends_on(o, id))
                .map(|o| o.symbol_id.clone()),
        );
        for v in std::iter::once(sv).chain(base) {
            if let Some(p) = &v.parent_id {
                out.insert(p.clone());
            }
            let names = self.policy.structural_types(v);
            if !names.is_empty() {
                let targets: BTreeSet<SymbolId> = v
                    .refs
                    .iter()
                    .filter(|e| e.kind != EdgeKind::Unresolved && e.kind != EdgeKind::Calls)
                    .map(|e| e.to.clone())
                    .collect();
                for (tid, t) in self.versions(&targets)? {
                    if names.contains(&t.display_name.as_str()) {
                        out.insert(tid);
                    }
                }
            }
        }
        out.remove(id);
        Ok(out)
    }
}

fn fallback(mut plan: ImpactTestPlan, reason: String) -> ImpactTestPlan {
    plan.fallback_to_full = true;
    plan.fallback_reason = Some(reason);
    plan
}

fn plan(
    store: &dyn ObjectStore,
    snapshot_id: &str,
    overlay: &Overlay<'_>,
    seed_symbols: &BTreeSet<SymbolId>,
    seed_containers: &BTreeSet<ContainerId>,
    policy: &dyn ImpactPolicy,
) -> Result<ImpactTestPlan, StoreError> {
    let mut walk = Walk {
        store,
        snapshot_id,
        overlay,
        paths: BTreeMap::new(),
        policy,
        directives: std::cell::OnceCell::new(),
    };
    let mut result = ImpactTestPlan::default();
    let mut reason: Option<String> = None;

    // 1. Seeds: the symbols plus every member (base and staged) of the seed containers.
    let mut seeds: BTreeSet<SymbolId> = seed_symbols.clone();
    for cid in seed_containers {
        for sv in store.container_members_in_snapshot(snapshot_id, cid)? {
            seeds.insert(sv.symbol_id);
        }
        seeds.extend(
            overlay
                .symbols
                .values()
                .filter(|sv| &sv.container_id == cid)
                .map(|sv| sv.symbol_id.clone()),
        );
    }
    walk.load_paths(seed_containers)?;
    for cid in seed_containers {
        let path = walk.path(cid).to_string();
        if reason.is_none() && policy.global_input(&path) {
            reason = Some(format!(
                "touched `{path}` (manifest / build script / test config)"
            ));
        }
    }

    // A seed inside a test file must never yield a narrowed EMPTY plan (step 4).
    let mut test_seed: Option<String> = seed_containers
        .iter()
        .map(|cid| walk.path(cid))
        .find(|p| policy.test_path(p))
        .map(|p| format!("container `{p}`"));

    // 2. Cycle-safe BFS over reverse edges, one layer per round.
    let mut depth_of: BTreeMap<SymbolId, usize> = BTreeMap::new();
    let mut frontier: BTreeSet<SymbolId> = seeds;
    let mut depth = 0usize;
    let mut tests: BTreeMap<SymbolId, ImpactedTest> = BTreeMap::new();
    let mut names: BTreeSet<String> = BTreeSet::new();
    // Visited symbols per policy-defined external scope, for the external coverage check.
    let mut exported: BTreeMap<String, Vec<SymbolVersion>> = BTreeMap::new();
    while !frontier.is_empty() {
        for id in &frontier {
            depth_of.insert(id.clone(), depth);
        }
        if depth_of.len() > MAX_IMPACT_VISITED {
            result.visited_symbols = depth_of.len();
            return Ok(fallback(
                result,
                format!("impact BFS exceeded the {MAX_IMPACT_VISITED}-symbol safety cap"),
            ));
        }
        let versions = walk.versions(&frontier)?;
        let bases = if depth == 0 {
            store.get_symbols_in_snapshot(snapshot_id, &frontier)?
        } else {
            BTreeMap::new()
        };
        let ctrs: BTreeSet<ContainerId> = versions
            .values()
            .map(|sv| sv.container_id.clone())
            .collect();
        walk.load_paths(&ctrs)?;
        let mut next: BTreeSet<SymbolId> = BTreeSet::new();
        for (id, sv) in &versions {
            let path = walk.path(&sv.container_id).to_string();
            if depth == 0 && test_seed.is_none() && policy.test_path(&path) {
                test_seed = Some(format!("`{}` in `{path}`", sv.display_name));
            }
            let test = if overlay.deleted.contains(&sv.container_id) {
                None
            } else {
                policy.test_names(sv, &path)
            };
            if depth == 0 && reason.is_none() {
                let base = bases.get(id);
                let macro_def = [Some(sv), base].into_iter().flatten().any(|v| {
                    policy.opaque_expansion(v, test.as_ref().is_some_and(|names| !names.is_empty()))
                });
                if macro_def {
                    reason = Some(format!(
                        "seed `{}` is a macro (its expansion sites are invisible to the graph)",
                        sv.display_name
                    ));
                } else if policy.global_input(&path) {
                    reason = Some(format!(
                        "touched `{path}` (manifest / build script / test config)"
                    ));
                }
            }
            if let Some(pkg) = policy.external_scope(sv, &path) {
                exported
                    .entry(pkg.to_string())
                    .or_default()
                    .push(sv.clone());
            }
            if test.as_ref().is_none_or(Vec::is_empty) {
                names.insert(sv.display_name.clone());
            }
            if let Some(test_names) = test {
                tests.insert(
                    id.clone(),
                    ImpactedTest {
                        symbol_id: id.clone(),
                        name: sv.display_name.clone(),
                        kind: sv.kind.clone(),
                        language: sv.language.clone(),
                        container_id: sv.container_id.clone(),
                        path,
                        test_names,
                        depth,
                    },
                );
            }
            for n in walk.neighbours(sv, bases.get(id))? {
                if !depth_of.contains_key(&n) {
                    next.insert(n);
                }
            }
        }
        // Ids with no version anywhere (dangling edges) are still visited, never expanded.
        frontier = next;
        depth += 1;
    }
    result.visited_symbols = depth_of.len();

    // 3. Coverage: an unresolved edge naming a visited symbol may hide a caller (and its tests).
    if reason.is_none() {
        reason = coverage_gap(store, snapshot_id, &names)?;
    }
    if reason.is_none() {
        let visited: BTreeSet<SymbolId> = depth_of.keys().cloned().collect();
        reason = policy.external_gap(store, snapshot_id, &exported, &visited)?;
    }

    // 4. No test reached: fail open when the snapshot holds no test symbol at all.
    result.tests = tests.into_values().collect();
    result
        .tests
        .sort_by(|a, b| (&a.path, &a.name, &a.symbol_id).cmp(&(&b.path, &b.name, &b.symbol_id)));
    if reason.is_none()
        && result.tests.is_empty()
        && let Some(seed) = &test_seed
    {
        reason = Some(format!(
            "seed {seed} lives in a test file but selects no runnable test"
        ));
    }
    if reason.is_none() && result.tests.is_empty() && !snapshot_has_tests(&mut walk)? {
        reason = Some("no test symbols found in the snapshot".to_string());
    }
    Ok(match reason {
        Some(r) => fallback(result, r),
        None => result,
    })
}

/// `Some(reason)` when an unresolved edge in the snapshot names one of `names`.
fn coverage_gap(
    store: &dyn ObjectStore,
    snapshot_id: &str,
    names: &BTreeSet<String>,
) -> Result<Option<String>, StoreError> {
    let mut checked = 0usize;
    for name in names {
        let (total, matching) = store.unresolved_edge_stats_in_snapshot(snapshot_id, name)?;
        if total == 0 {
            // The adapter reports no unresolved edges at all: nothing more to learn.
            return Ok(None);
        }
        if matching > 0 {
            return Ok(Some(format!(
                "{matching} unresolved edge(s) name `{name}`: callers may be hidden from the graph"
            )));
        }
        checked += 1;
        if checked >= MAX_COVERAGE_NAMES {
            return Ok(Some(format!(
                "more than {MAX_COVERAGE_NAMES} impacted names to check against unresolved edges"
            )));
        }
    }
    Ok(None)
}

/// Whether the snapshot (or the overlay) holds at least one test symbol.
fn snapshot_has_tests(walk: &mut Walk<'_>) -> Result<bool, StoreError> {
    let staged: Vec<SymbolVersion> = walk.overlay.symbols.values().cloned().collect();
    let mut candidates = staged;
    for marker in walk.policy.probe_markers() {
        candidates.extend(walk.store.grep_in_snapshot(
            walk.snapshot_id,
            &marker,
            TEST_PROBE_LIMIT,
        )?);
    }
    let ctrs: BTreeSet<ContainerId> = candidates
        .iter()
        .map(|sv| sv.container_id.clone())
        .collect();
    walk.load_paths(&ctrs)?;
    Ok(candidates.iter().any(|sv| {
        let current = walk.overlay.symbols.get(&sv.symbol_id).unwrap_or(sv);
        walk.policy
            .test_names(current, walk.path(&current.container_id))
            .is_some()
    }))
}
