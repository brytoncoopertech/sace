//! Graph completeness audit (`graph_health`, `list_unresolved`), observed-runtime and declared
//! (directive) caller lookups, and the downward unresolved-edge ratchet (issue #39).
//!
//! Language-agnostic by construction: an unresolved edge is any [`EdgeKind::Unresolved`] ref,
//! adapter bookkeeping keys (`md-broken-link:...`, `html-ref:...`, `sql-unknown-table:...`) are
//! recognised purely by their `word-word:` key shape ([`is_marker_key`]), and the two escape-hatch
//! directives are plain comment text. Observed-runtime edges never enter `SymbolVersion::refs`
//! (those are hashed and re-derived by adapters): they live beside the static graph in the store
//! ([`ObjectStore::record_runtime_edges`]) and are unioned in only at read time.

use crate::store::{ObjectStore, StoreError};
use sace_model::{ContainerId, Diagnostic, EdgeKind, Snapshot, SymbolId, SymbolVersion};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Directive declaring a call the static extractor cannot see (`@sace-calls <target>`).
pub const CALLS_DIRECTIVE: &str = "@sace-calls";

/// Directive declaring a genuinely dynamic dispatch boundary (`@sace-dynamic <target>`).
pub const DYNAMIC_DIRECTIVE: &str = "@sace-dynamic";

/// Mode of the commit-time unresolved-edge ratchet ([`check_unresolved_ratchet`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnresolvedRatchet {
    /// No check (default).
    #[default]
    Off,
    /// Reject a commit whose written symbols carry strictly MORE undeclared unresolved edges than
    /// their base versions; preserving or reducing the count always commits.
    Downward,
    /// Reject a commit leaving ANY undeclared unresolved edge on a written symbol.
    Strict,
}

impl UnresolvedRatchet {
    /// Parse `off` / `downward` / `strict` (case-insensitive, surrounding whitespace ignored).
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "off" | "" => Some(Self::Off),
            "downward" => Some(Self::Downward),
            "strict" => Some(Self::Strict),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Downward => "downward",
            Self::Strict => "strict",
        }
    }
}

/// Whether an unresolved edge target is an adapter bookkeeping key (`md-broken-link:x`,
/// `html-ref:x`, `ng-member:x`, `sql-unknown-table:x`, ...): a `[a-z0-9-]+` prefix containing a
/// `-`, then `:`. Such keys are consumed by adapter / cross-language passes and say nothing about
/// call-graph completeness, so they are reported separately and never ratcheted.
pub fn is_marker_key(to: &str) -> bool {
    let Some((prefix, _)) = to.split_once(':') else {
        return false;
    };
    prefix.contains('-')
        && prefix.starts_with(|c: char| c.is_ascii_lowercase())
        && prefix
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-')
}

fn is_target_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '$' | '.' | ':' | '/' | '#' | '-' | '\\')
}

/// Every directive target (`@sace-calls x` / `@sace-dynamic x`) declared in `text`. The keyword
/// must be followed by spaces or tabs and a target starting with a letter, digit, `_` or `$`;
/// trailing `.` / `:` / `,`-style punctuation is dropped. Anything else (e.g. a placeholder in
/// angle brackets) is ignored, never an error.
pub fn declared_targets(text: &str) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    for keyword in [CALLS_DIRECTIVE, DYNAMIC_DIRECTIVE] {
        let mut rest = text;
        while let Some(pos) = rest.find(keyword) {
            rest = &rest[pos + keyword.len()..];
            let trimmed = rest.trim_start_matches([' ', '\t']);
            if trimmed.len() == rest.len()
                || !trimmed.starts_with(|c: char| c.is_alphanumeric() || c == '_' || c == '$')
            {
                continue;
            }
            let end = trimmed
                .char_indices()
                .find(|&(_, c)| !is_target_char(c))
                .map_or(trimmed.len(), |(i, _)| i);
            let target = trimmed[..end].trim_end_matches(['.', ':', '/', '#', '-']);
            if !target.is_empty() {
                out.insert(target);
            }
        }
    }
    out
}

/// Directive targets declared in `sv`'s body or doc.
pub fn symbol_declared_targets(sv: &SymbolVersion) -> BTreeSet<&str> {
    let mut out = declared_targets(&sv.body);
    out.extend(declared_targets(&sv.doc));
    out
}

/// The last identifier segment of a name, path or specifier (`./a.js#Foo` -> `Foo`,
/// `self.handler` -> `handler`, `crate::x::run` -> `run`).
pub fn tail_identifier(name: &str) -> &str {
    name.rsplit(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'))
        .find(|s| !s.is_empty())
        .unwrap_or("")
}

/// Whether directive target `declared` covers unresolved edge target `to`.
pub fn declaration_covers(declared: &str, to: &str) -> bool {
    declared == to || crate::search::unresolved_names_target(to, tail_identifier(declared))
}

/// Undeclared, non-marker unresolved edge targets of `sv` (the ratcheted / scored set).
pub fn counted_unresolved(sv: &SymbolVersion) -> BTreeSet<&str> {
    if !sv.alive {
        return BTreeSet::new();
    }
    let declared = symbol_declared_targets(sv);
    sv.refs
        .iter()
        .filter(|e| e.kind == EdgeKind::Unresolved && !is_marker_key(&e.to))
        .map(|e| e.to.as_str())
        .filter(|to| !declared.iter().any(|d| declaration_covers(d, to)))
        .collect()
}

/// The unresolved-edge ratchet over a transaction's (re-analysed) `writes` against their `base`
/// versions. Only written symbols are compared: Phase 2's write-conflict guard pins their base to
/// `HEAD`, so the comparison is exact for what lands.
pub fn check_unresolved_ratchet(
    mode: UnresolvedRatchet,
    base: &Snapshot,
    writes: &BTreeMap<SymbolId, SymbolVersion>,
) -> Result<(), Vec<Diagnostic>> {
    let suggestion = format!(
        "resolve the reference (import it or fix the name); for a genuinely dynamic boundary add \
         a `{DYNAMIC_DIRECTIVE}` or `{CALLS_DIRECTIVE}` comment naming the target"
    );
    match mode {
        UnresolvedRatchet::Off => Ok(()),
        UnresolvedRatchet::Strict => {
            let diags: Vec<Diagnostic> = writes
                .values()
                .filter_map(|sv| {
                    let names = counted_unresolved(sv);
                    (!names.is_empty()).then(|| Diagnostic {
                        symbol_id: sv.symbol_id.clone(),
                        line: 1,
                        message: format!(
                            "unresolved-edge ratchet (strict): `{}` has {} unresolved edge(s): {}",
                            sv.display_name,
                            names.len(),
                            quoted(&names)
                        ),
                        suggestion: Some(suggestion.clone()),
                    })
                })
                .collect();
            if diags.is_empty() { Ok(()) } else { Err(diags) }
        }
        UnresolvedRatchet::Downward => {
            let mut before = 0usize;
            let mut after = 0usize;
            let mut grown: Vec<(&SymbolVersion, BTreeSet<&str>)> = Vec::new();
            for (sid, sv) in writes {
                let old: BTreeSet<&str> = base
                    .symbols
                    .get(sid)
                    .map(counted_unresolved)
                    .unwrap_or_default();
                let new = counted_unresolved(sv);
                before += old.len();
                after += new.len();
                let added: BTreeSet<&str> = new.difference(&old).copied().collect();
                if !added.is_empty() {
                    grown.push((sv, added));
                }
            }
            if after <= before {
                return Ok(());
            }
            Err(grown
                .into_iter()
                .map(|(sv, added)| Diagnostic {
                    symbol_id: sv.symbol_id.clone(),
                    line: 1,
                    message: format!(
                        "unresolved-edge ratchet (downward): `{}` adds unresolved edge(s) {} \
                         (written symbols: {before} -> {after} unresolved edges)",
                        sv.display_name,
                        quoted(&added)
                    ),
                    suggestion: Some(suggestion.clone()),
                })
                .collect())
        }
    }
}

fn quoted(names: &BTreeSet<&str>) -> String {
    names
        .iter()
        .map(|n| format!("`{n}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Per-container edge counts: the unit both `graph_health` backends produce.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ContainerTally {
    pub container_id: ContainerId,
    pub path: String,
    pub language: String,
    /// Distinct resolved dependency targets (any non-`Unresolved` ref, plus the structural
    /// parent) summed over the container's live symbols.
    pub resolved: usize,
    /// Distinct non-marker `Unresolved` targets summed over its live symbols.
    pub unresolved: usize,
    /// Distinct adapter bookkeeping keys ([`is_marker_key`]).
    pub markers: usize,
}

/// `resolved / (resolved + unresolved)` completeness of one bucket (`1.0` when it has no edges).
#[derive(Debug, Clone, Copy, PartialEq, Default, Serialize, Deserialize)]
pub struct Completeness {
    pub resolved: usize,
    pub unresolved: usize,
    pub score: f64,
}

impl Completeness {
    fn add(&mut self, resolved: usize, unresolved: usize) {
        self.resolved += resolved;
        self.unresolved += unresolved;
    }

    fn finish(mut self) -> Self {
        let total = self.resolved + self.unresolved;
        self.score = if total == 0 {
            1.0
        } else {
            ratio(self.resolved, total)
        };
        self
    }
}

#[expect(
    clippy::cast_precision_loss,
    reason = "edge counts stay far below 2^52; the score is a display ratio"
)]
fn ratio(part: usize, total: usize) -> f64 {
    part as f64 / total as f64
}

/// One container ranked by unresolved edges.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Hotspot {
    pub path: String,
    pub language: String,
    pub resolved: usize,
    pub unresolved: usize,
    pub score: f64,
}

/// `graph_health` result.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct GraphHealth {
    pub overall: Completeness,
    pub by_language: BTreeMap<String, Completeness>,
    /// Keyed by the container's parent directory (`.` for the repo root).
    pub by_directory: BTreeMap<String, Completeness>,
    /// Containers with the most unresolved edges (ties: lower score, then path).
    pub hotspots: Vec<Hotspot>,
    pub containers: usize,
    /// Adapter bookkeeping keys, excluded from every score.
    pub adapter_marker_edges: usize,
    /// Call edges recorded by `run_tests(record_runtime_edges: true)`.
    pub observed_runtime_edges: usize,
}

/// Parent directory of a container path (`.` at the root).
pub fn directory_of(path: &str) -> &str {
    match path.rsplit_once('/') {
        Some((dir, _)) if !dir.is_empty() => dir,
        _ => ".",
    }
}

impl GraphHealth {
    /// Aggregate per-container tallies; at most `top` hotspots (containers with >= 1 unresolved).
    pub fn from_tallies(
        tallies: &[ContainerTally],
        observed_runtime_edges: usize,
        top: usize,
    ) -> Self {
        let mut overall = Completeness::default();
        let mut by_language: BTreeMap<String, Completeness> = BTreeMap::new();
        let mut by_directory: BTreeMap<String, Completeness> = BTreeMap::new();
        let mut markers = 0usize;
        for t in tallies {
            overall.add(t.resolved, t.unresolved);
            by_language
                .entry(t.language.clone())
                .or_default()
                .add(t.resolved, t.unresolved);
            by_directory
                .entry(directory_of(&t.path).to_string())
                .or_default()
                .add(t.resolved, t.unresolved);
            markers += t.markers;
        }
        let mut hotspots: Vec<Hotspot> = tallies
            .iter()
            .filter(|t| t.unresolved > 0)
            .map(|t| {
                let c = Completeness {
                    resolved: t.resolved,
                    unresolved: t.unresolved,
                    score: 0.0,
                }
                .finish();
                Hotspot {
                    path: t.path.clone(),
                    language: t.language.clone(),
                    resolved: t.resolved,
                    unresolved: t.unresolved,
                    score: c.score,
                }
            })
            .collect();
        hotspots.sort_by(|a, b| {
            b.unresolved
                .cmp(&a.unresolved)
                .then_with(|| a.score.total_cmp(&b.score))
                .then_with(|| a.path.cmp(&b.path))
        });
        hotspots.truncate(top);
        Self {
            overall: overall.finish(),
            by_language: by_language
                .into_iter()
                .map(|(k, v)| (k, v.finish()))
                .collect(),
            by_directory: by_directory
                .into_iter()
                .map(|(k, v)| (k, v.finish()))
                .collect(),
            hotspots,
            containers: tallies.len(),
            adapter_marker_edges: markers,
            observed_runtime_edges,
        }
    }
}

/// [`ContainerTally`] of every container of an in-memory snapshot (the `ObjectStore` default).
pub fn snapshot_tallies(snap: &Snapshot) -> Vec<ContainerTally> {
    let mut by_ctr: BTreeMap<&str, (usize, usize, usize)> = BTreeMap::new();
    for (_, sv) in snap.live_symbols() {
        let mut resolved: BTreeSet<&str> = BTreeSet::new();
        let mut unresolved: BTreeSet<&str> = BTreeSet::new();
        for e in &sv.refs {
            if e.kind == EdgeKind::Unresolved {
                unresolved.insert(&e.to);
            } else {
                resolved.insert(&e.to);
            }
        }
        if let Some(p) = &sv.parent_id {
            resolved.insert(p);
        }
        let markers = unresolved.iter().filter(|to| is_marker_key(to)).count();
        let slot = by_ctr.entry(sv.container_id.as_str()).or_default();
        slot.0 += resolved.len();
        slot.1 += unresolved.len() - markers;
        slot.2 += markers;
    }
    snap.containers
        .values()
        .map(|c| {
            let (resolved, unresolved, markers) = by_ctr
                .get(c.container_id.as_str())
                .copied()
                .unwrap_or_default();
            ContainerTally {
                container_id: c.container_id.clone(),
                path: c.path_meta.clone(),
                language: c.language.clone(),
                resolved,
                unresolved,
                markers,
            }
        })
        .collect()
}

/// One non-marker unresolved edge of a live symbol.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct UnresolvedEdge {
    pub path: String,
    pub from_id: SymbolId,
    pub to_name: String,
    pub from_name: String,
    pub container_id: ContainerId,
    pub language: String,
}

/// Every non-marker unresolved edge of `snap` in containers under `path_prefix`, sorted by
/// `(path, from_id, to_name)` (the `ObjectStore` default).
pub fn snapshot_unresolved(snap: &Snapshot, path_prefix: &str) -> Vec<UnresolvedEdge> {
    let mut out = Vec::new();
    for (_, sv) in snap.live_symbols() {
        let Some(c) = snap.containers.get(&sv.container_id) else {
            continue;
        };
        if !c.path_meta.starts_with(path_prefix) {
            continue;
        }
        let names: BTreeSet<&str> = sv
            .refs
            .iter()
            .filter(|e| e.kind == EdgeKind::Unresolved && !is_marker_key(&e.to))
            .map(|e| e.to.as_str())
            .collect();
        for to in names {
            out.push(UnresolvedEdge {
                path: c.path_meta.clone(),
                from_id: sv.symbol_id.clone(),
                to_name: to.to_string(),
                from_name: sv.display_name.clone(),
                container_id: c.container_id.clone(),
                language: c.language.clone(),
            });
        }
    }
    out.sort();
    out
}

/// Why an edge is unresolved (`list_unresolved` category).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnresolvedCategory {
    ExternalDependency,
    DynamicDispatch,
    UntypedOrMissingAnnotation,
    LikelyBroken,
}

const DYNAMIC_MARKERS: &[&str] = &[
    "getattr",
    "setattr",
    "__call__",
    "eval",
    "reflect",
    "invoke",
    "call_user_func",
    "dispatch",
];

const RECEIVERS: &[&str] = &["self", "this", "cls", "$this", "super", "me"];

/// Deterministic, language-agnostic classification of one unresolved edge target.
///
/// - `declared`: an `@sace-dynamic` / `@sace-calls` directive on the source symbol covers it;
/// - `external`: `Some(true)` when the dependency index knows the name, `Some(false)` when it was
///   consulted and does not, `None` when no index is available;
/// - `repo_candidates`: live repo symbols whose display name equals [`tail_identifier`]`(to)`.
pub fn classify_unresolved(
    to: &str,
    declared: bool,
    external: Option<bool>,
    repo_candidates: usize,
) -> (UnresolvedCategory, &'static str) {
    use UnresolvedCategory::{
        DynamicDispatch, ExternalDependency, LikelyBroken, UntypedOrMissingAnnotation,
    };
    if declared {
        return (
            DynamicDispatch,
            "declared by a directive on the calling symbol",
        );
    }
    if external == Some(true) {
        return (ExternalDependency, "name found in the dependency index");
    }
    let lower = to.to_ascii_lowercase();
    if to.contains(['[', '(', '{', '*', '?']) || DYNAMIC_MARKERS.iter().any(|m| lower.contains(m)) {
        return (DynamicDispatch, "computed / reflective target expression");
    }
    if to.starts_with("./") || to.starts_with("../") || to.starts_with('/') {
        return (
            LikelyBroken,
            "relative module path that resolves to no container",
        );
    }
    if let Some((receiver, _)) = to.split_once("->").or_else(|| to.split_once('.'))
        && (RECEIVERS.contains(&receiver)
            || (!receiver.is_empty()
                && receiver.starts_with(|c: char| c.is_lowercase() || c == '_')
                && repo_candidates > 0))
    {
        return (
            UntypedOrMissingAnnotation,
            "member access on a receiver whose type is unknown (add a type annotation)",
        );
    }
    if repo_candidates > 0 {
        return (
            LikelyBroken,
            "a repo symbol has this name but the reference does not bind to it (missing import?)",
        );
    }
    if to.starts_with('@') || to.contains("::") || to.contains(['.', '/', ':']) {
        return (ExternalDependency, "package / module path outside the repo");
    }
    if external == Some(false) {
        return (
            LikelyBroken,
            "no repo symbol and no dependency has this name",
        );
    }
    (
        ExternalDependency,
        "no repo symbol has this name (builtin or third-party?)",
    )
}

/// Live symbols that call `target_id` according to recorded runtime observations, in
/// `snapshot_id` (dead or absent callers are dropped at read time).
pub fn runtime_callers(
    store: &dyn ObjectStore,
    snapshot_id: &str,
    target_id: &str,
) -> Result<BTreeSet<SymbolId>, StoreError> {
    let from: BTreeSet<SymbolId> = store
        .runtime_edges_to(target_id)?
        .into_iter()
        .map(|e| e.from)
        .filter(|f| f != target_id)
        .collect();
    if from.is_empty() {
        return Ok(from);
    }
    Ok(store
        .get_symbols_in_snapshot(snapshot_id, &from)?
        .into_iter()
        .filter(|(_, sv)| sv.alive)
        .map(|(id, _)| id)
        .collect())
}

/// Live symbols whose `@sace-calls` / `@sace-dynamic` directive names `target` (by symbol id,
/// display name, or a qualified name ending in it).
pub fn declared_callers(
    store: &dyn ObjectStore,
    snapshot_id: &str,
    target: &SymbolVersion,
) -> Result<BTreeSet<SymbolId>, StoreError> {
    Ok(DirectiveIndex::load(store, snapshot_id)?.callers_of(target))
}

/// Every live directive-bearing symbol of one snapshot with the targets it declares: the two
/// snapshot-wide body greps of [`declared_callers`] done ONCE, then answering
/// [`Self::callers_of`] for any number of targets (an impact walk asks for every symbol it
/// visits).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DirectiveIndex {
    declarers: BTreeMap<SymbolId, BTreeSet<String>>,
}

impl DirectiveIndex {
    pub fn load(store: &dyn ObjectStore, snapshot_id: &str) -> Result<Self, StoreError> {
        let mut declarers: BTreeMap<SymbolId, BTreeSet<String>> = BTreeMap::new();
        for keyword in [CALLS_DIRECTIVE, DYNAMIC_DIRECTIVE] {
            for sv in store.grep_in_snapshot(snapshot_id, keyword, usize::MAX)? {
                if sv.alive {
                    declarers
                        .entry(sv.symbol_id.clone())
                        .or_default()
                        .extend(symbol_declared_targets(&sv).into_iter().map(str::to_owned));
                }
            }
        }
        Ok(Self { declarers })
    }

    /// Declarers (other than `target` itself) naming `target`, as [`declared_callers`].
    pub fn callers_of(&self, target: &SymbolVersion) -> BTreeSet<SymbolId> {
        self.declarers
            .iter()
            .filter(|(id, _)| **id != target.symbol_id)
            .filter(|(_, targets)| {
                targets.iter().any(|d| {
                    *d == target.symbol_id
                        || *d == target.display_name
                        || tail_identifier(d) == target.display_name
                })
            })
            .map(|(id, _)| id.clone())
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sace_model::{Container, DependencyEdge};

    fn sym(
        id: &str,
        ctr: &str,
        body: &str,
        unresolved: &[&str],
        resolved: &[&str],
    ) -> SymbolVersion {
        let mut refs = BTreeSet::new();
        for u in unresolved {
            refs.insert(DependencyEdge {
                to: (*u).to_string(),
                kind: EdgeKind::Unresolved,
            });
        }
        for r in resolved {
            refs.insert(DependencyEdge {
                to: (*r).to_string(),
                kind: EdgeKind::Calls,
            });
        }
        SymbolVersion {
            symbol_id: id.into(),
            alive: true,
            language: "toy".into(),
            kind: "function".into(),
            display_name: id.into(),
            namespace: "value".into(),
            container_id: ctr.into(),
            parent_id: None,
            visibility: "pub".into(),
            body: body.into(),
            doc: String::new(),
            contract: sace_model::Contract::new("toy", id),
            refs,
            order_rank: 0,
            body_hash: String::new(),
            version_hash: format!("v_{id}"),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        }
    }

    fn kw(keyword: &str, target: &str) -> String {
        format!("# {keyword} {target}")
    }

    #[test]
    fn markers_are_recognised_by_key_shape_only() {
        for m in [
            "md-broken-link:x.md",
            "html-ref:a",
            "ng-member:foo",
            "sql-unknown-table:t",
            "md-offsnapshot-link:a",
        ] {
            assert!(is_marker_key(m), "{m}");
        }
        for n in [
            "node:fs",
            "std::fmt",
            "./a-b.js#X",
            "Foo",
            "a-b",
            "http://x-y",
        ] {
            assert!(!is_marker_key(n), "{n}");
        }
    }

    #[test]
    fn directive_targets_need_whitespace_and_a_real_name() {
        let text = format!(
            "{}\n{}\n// {CALLS_DIRECTIVE} <target>\n\"{CALLS_DIRECTIVE}\"",
            kw(CALLS_DIRECTIVE, "pkg.handler."),
            kw(DYNAMIC_DIRECTIVE, "on_event")
        );
        let got: Vec<&str> = declared_targets(&text).into_iter().collect();
        assert_eq!(got, vec!["on_event", "pkg.handler"]);
        assert_eq!(tail_identifier("./a.js#Foo"), "Foo");
        assert_eq!(tail_identifier("crate::x::run"), "run");
        assert!(declaration_covers("pkg.handler", "self.handler"));
        assert!(!declaration_covers("pkg.handler", "self.other"));
    }

    #[test]
    fn downward_ratchet_rejects_growth_and_accepts_fix_or_preserve() {
        let mut base = Snapshot::default();
        let old = sym("a", "c", "x", &["missing_one"], &[]);
        base.symbols.insert("a".into(), old.clone());
        let mut writes = BTreeMap::new();
        // Preserve: same unresolved set.
        writes.insert("a".into(), sym("a", "c", "y", &["missing_one"], &[]));
        assert!(check_unresolved_ratchet(UnresolvedRatchet::Downward, &base, &writes).is_ok());
        // Fix: fewer.
        writes.insert("a".into(), sym("a", "c", "z", &[], &["b"]));
        assert!(check_unresolved_ratchet(UnresolvedRatchet::Downward, &base, &writes).is_ok());
        // Grow: rejected, naming the new edge.
        writes.insert(
            "a".into(),
            sym("a", "c", "w", &["missing_one", "ghost"], &[]),
        );
        let diags = check_unresolved_ratchet(UnresolvedRatchet::Downward, &base, &writes)
            .expect_err("growth must be rejected");
        assert_eq!(diags.len(), 1);
        assert!(diags[0].message.contains("`ghost`"), "{}", diags[0].message);
        // Off never rejects; markers never count; a declared boundary never counts.
        assert!(check_unresolved_ratchet(UnresolvedRatchet::Off, &base, &writes).is_ok());
        writes.insert(
            "a".into(),
            sym("a", "c", "v", &["missing_one", "md-broken-link:x.md"], &[]),
        );
        assert!(check_unresolved_ratchet(UnresolvedRatchet::Downward, &base, &writes).is_ok());
        let body = kw(DYNAMIC_DIRECTIVE, "ghost");
        writes.insert(
            "a".into(),
            sym("a", "c", &body, &["missing_one", "ghost"], &[]),
        );
        assert!(check_unresolved_ratchet(UnresolvedRatchet::Downward, &base, &writes).is_ok());
        // Strict rejects any remaining undeclared edge, even an old one.
        let diags = check_unresolved_ratchet(UnresolvedRatchet::Strict, &base, &writes)
            .expect_err("strict rejects leftovers");
        assert!(diags[0].message.contains("missing_one"));
        assert_eq!(
            UnresolvedRatchet::parse(" Downward "),
            Some(UnresolvedRatchet::Downward)
        );
        assert_eq!(UnresolvedRatchet::parse("nope"), None);
    }

    #[test]
    fn tallies_and_health_aggregate_per_language_and_directory() {
        let mut snap = Snapshot::default();
        for (cid, path, lang) in [("c1", "src/a.py", "python"), ("c2", "lib/b.ts", "ts")] {
            snap.containers
                .insert(cid.into(), Container::new(cid, lang, "file", path, false));
        }
        let a = sym("a", "c1", "", &["x", "y", "md-broken-link:z"], &["b"]);
        let b = sym("b", "c2", "", &[], &["a", "a2"]);
        snap.symbols.insert("a".into(), a);
        snap.symbols.insert("b".into(), b);
        let tallies = snapshot_tallies(&snap);
        let h = GraphHealth::from_tallies(&tallies, 3, 10);
        assert_eq!((h.overall.resolved, h.overall.unresolved), (3, 2));
        assert!((h.overall.score - 0.6).abs() < 1e-9);
        assert_eq!(h.adapter_marker_edges, 1);
        assert_eq!(h.observed_runtime_edges, 3);
        assert_eq!(h.by_language["python"].unresolved, 2);
        assert!((h.by_directory["lib"].score - 1.0).abs() < 1e-9);
        assert_eq!(h.hotspots.len(), 1);
        assert_eq!(h.hotspots[0].path, "src/a.py");
        let rows = snapshot_unresolved(&snap, "src/");
        let names: Vec<&str> = rows.iter().map(|r| r.to_name.as_str()).collect();
        assert_eq!(names, vec!["x", "y"]);
        assert!(snapshot_unresolved(&snap, "lib/").is_empty());
    }

    #[test]
    fn classification_is_deterministic() {
        use UnresolvedCategory::{
            DynamicDispatch, ExternalDependency, LikelyBroken, UntypedOrMissingAnnotation,
        };
        assert_eq!(classify_unresolved("x", true, None, 0).0, DynamicDispatch);
        assert_eq!(
            classify_unresolved("lodash", false, Some(true), 0).0,
            ExternalDependency
        );
        assert_eq!(
            classify_unresolved("getattr(mod, name)", false, None, 0).0,
            DynamicDispatch
        );
        assert_eq!(
            classify_unresolved("./gone.js#X", false, None, 0).0,
            LikelyBroken
        );
        assert_eq!(
            classify_unresolved("self.run", false, None, 0).0,
            UntypedOrMissingAnnotation
        );
        assert_eq!(
            classify_unresolved("helper", false, None, 2).0,
            LikelyBroken
        );
        assert_eq!(
            classify_unresolved("std::fmt", false, None, 0).0,
            ExternalDependency
        );
        assert_eq!(
            classify_unresolved("typo_name", false, Some(false), 0).0,
            LikelyBroken
        );
    }
}
