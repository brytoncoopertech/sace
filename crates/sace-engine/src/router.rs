//! Multi-language polyglot router: ONE [`LanguageAdapter`] over several per-language adapters,
//! so a single `sace-mcp` server and a single store manage TypeScript + Python + Rust (and any
//! future language) together, with cross-language contracts ([`crate::cross_lang`]) on top.
//!
//! Every call is routed by `SymbolVersion::language` / `Container::language`. Each child only
//! ever sees a sub-snapshot of ITS language (so `tsgo` never reads `.rs` files and `rustc` never
//! reads `.ts` files), with `CrossLangContract` edges stripped; the router adds those edges back
//! (`analyze_symbol`) and checks the contracts across the full polyglot snapshot
//! (`validate_scoped`). A symbol or container of an unregistered language fails closed.
//!
//! An optional FALLBACK route ([`RouterAdapter::register_fallback`], e.g. the built-in `text`
//! passthrough behind `--adapter text=builtin`) only receives the paths it claims that no
//! specific route owns: a registered `rust` / `config` / `markdown` / ... adapter always keeps
//! its own files. Without a fallback, unrouted paths stay unrouted.
//!
//! Pure: no I/O, deterministic `BTreeMap` routing.

use crate::adapter::{
    CompatClass, ContainerMoveRequest, InMemoryParseError, LanguageAdapter, MovePlan, ParsedSymbol,
    SoundnessMode, SplicePolicy,
};
use crate::cross_lang;
use sace_model::{
    ContainerId, Contract, DependencyEdge, Diagnostic, EdgeKind, ProjectedContainer, Snapshot,
    SymbolId, SymbolVersion,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

/// `(language, repo-relative path) -> may that language import the path?` (see
/// [`RouterAdapter::set_path_filter`]).
pub type PathFilter = Arc<dyn Fn(&str, &str) -> bool + Send + Sync>;

/// `part` (imported by `language`) without the containers `filter` refuses, their symbols and
/// every edge into them. Shared by [`RouterAdapter`] and adapters that wrap it from the outside
/// (the Markdown overlay), so one `sace.toml` scope applies to every import path.
pub fn scope_snapshot(filter: &PathFilter, language: &str, mut part: Snapshot) -> Snapshot {
    part.containers
        .retain(|_, c| filter(language, &c.path_meta));
    let kept = &part.containers;
    let dropped: BTreeSet<String> = part
        .symbols
        .iter()
        .filter(|(_, sv)| !kept.contains_key(&sv.container_id))
        .map(|(id, _)| id.clone())
        .collect();
    if dropped.is_empty() {
        return part;
    }
    part.symbols.retain(|id, _| !dropped.contains(id));
    for sv in part.symbols.values_mut() {
        sv.refs.retain(|e| !dropped.contains(&e.to));
    }
    for c in part.containers.values_mut() {
        let before = c.members.len();
        c.members.retain(|m| !dropped.contains(m));
        if c.members.len() != before {
            c.rehash();
        }
    }
    part
}

/// Default file-extension → language table used by `import_files` / `language_for_path`
/// (only languages that have a registered adapter are ever used).
const DEFAULT_EXTENSIONS: &[(&str, &str)] = &[
    ("ts", "typescript"),
    ("tsx", "typescript"),
    ("mts", "typescript"),
    ("cts", "typescript"),
    ("py", "python"),
    ("pyi", "python"),
    ("rs", "rust"),
    ("js", "javascript"),
    ("jsx", "javascript"),
    ("mjs", "javascript"),
    ("cjs", "javascript"),
    ("go", "go"),
    ("qnt", "quint"),
    ("swift", "swift"),
    ("lean", "lean"),
    ("vue", "vue"),
    ("svelte", "svelte"),
    ("astro", "astro"),
    ("java", "java"),
    ("kt", "kotlin"),
    ("cs", "csharp"),
    ("php", "php"),
    ("md", "markdown"),
    ("mdc", "markdown"),
    ("css", "css"),
    ("scss", "css"),
    ("sass", "css"),
    ("less", "css"),
    ("html", "html"),
    ("htm", "html"),
    ("svg", "html"),
    ("json", "config"),
    ("jsonc", "config"),
    ("toml", "config"),
    ("yaml", "config"),
    ("yml", "config"),
    ("dockerfile", "config"),
    ("sh", "config"),
    ("bash", "config"),
    ("sql", "sql"),
];

struct Routed {
    adapter: Arc<dyn LanguageAdapter>,
    mode: SoundnessMode,
    discover_import_paths: Option<DiscoverImportPaths>,
}

/// See the module docs.
pub struct RouterAdapter {
    routes: BTreeMap<String, Routed>,
    extensions: BTreeMap<String, String>,
    fallback: Option<String>,
    reserved: BTreeSet<String>,
    label: String,
    path_filter: Option<PathFilter>,
}

impl fmt::Debug for RouterAdapter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let langs: BTreeMap<&str, SoundnessMode> = self
            .routes
            .iter()
            .map(|(l, r)| (l.as_str(), r.mode))
            .collect();
        f.debug_struct("RouterAdapter")
            .field("languages", &langs)
            .field("extensions", &self.extensions)
            .field("fallback", &self.fallback)
            .field("reserved", &self.reserved)
            .field("path_filter", &self.path_filter.is_some())
            .finish_non_exhaustive()
    }
}

impl Default for RouterAdapter {
    fn default() -> Self {
        Self::new()
    }
}

impl RouterAdapter {
    pub fn new() -> Self {
        Self {
            routes: BTreeMap::new(),
            extensions: DEFAULT_EXTENSIONS
                .iter()
                .map(|(e, l)| ((*e).to_string(), (*l).to_string()))
                .collect(),
            fallback: None,
            reserved: BTreeSet::new(),
            label: "polyglot".into(),
            path_filter: None,
        }
    }

    /// Restrict which paths each language imports: a path `filter(language, path)` refuses is
    /// routed to no adapter (so it is never imported and a new container there fails closed),
    /// and `import_repo` drops the containers a child imported there, with their symbols and
    /// every edge into them. The repo layout config (`sace.toml` excludes / includes, #142)
    /// supplies it; without one, routing is unchanged.
    pub fn set_path_filter(&mut self, filter: PathFilter) {
        self.path_filter = Some(filter);
    }

    fn admits(&self, language: &str, path: &str) -> bool {
        self.path_filter
            .as_ref()
            .is_none_or(|filter| filter(language, path))
    }

    /// `part` (imported by `language`) without the containers the path filter refuses.
    fn scoped_part(&self, language: &str, part: Snapshot) -> Snapshot {
        match &self.path_filter {
            None => part,
            Some(filter) => scope_snapshot(filter, language, part),
        }
    }

    /// Register `adapter` as the handler of `language` (the name symbols / containers carry),
    /// using the adapter's own soundness mode. Replaces any previous handler of `language`.
    pub fn register(&mut self, language: impl Into<String>, adapter: Box<dyn LanguageAdapter>) {
        let mode = adapter.soundness_mode();
        self.register_with_mode(language, adapter, mode);
    }

    /// [`Self::register`] with an explicit soundness mode for this route.
    pub fn register_with_mode(
        &mut self,
        language: impl Into<String>,
        adapter: Box<dyn LanguageAdapter>,
        mode: SoundnessMode,
    ) {
        self.register_shared_with_mode(language, Arc::from(adapter), mode);
    }

    /// Register a route that can share its adapter with another router.
    pub fn register_shared_with_mode(
        &mut self,
        language: impl Into<String>,
        adapter: Arc<dyn LanguageAdapter>,
        mode: SoundnessMode,
    ) {
        self.routes.insert(
            language.into(),
            Routed {
                adapter,
                mode,
                discover_import_paths: None,
            },
        );
    }

    /// Builder form of [`Self::register`].
    pub fn with(mut self, language: impl Into<String>, adapter: Box<dyn LanguageAdapter>) -> Self {
        self.register(language, adapter);
        self
    }

    /// Map file extension `ext` (without the dot) to `language` for imports and new containers.
    pub fn with_extension(mut self, ext: impl Into<String>, language: impl Into<String>) -> Self {
        self.extensions.insert(ext.into(), language.into());
        self
    }

    /// Register `adapter` as the FALLBACK route of `language` (e.g. the built-in `text`
    /// passthrough): it serves every symbol / container of `language` like any route, but a path
    /// is only routed to it when it claims the path itself (`language_for_path`), no specific
    /// route does, and the extension table does not give the path's extension (any case) to a
    /// registered or [reserved](Self::reserve_language) language. So `.rs` stays `rust`, `.toml`
    /// stays `config`, `.md` stays `markdown` whenever those adapters are configured, and with
    /// no fallback registered every unrouted path keeps failing closed. Replaces any previous
    /// fallback (whose language stays registered as a plain route).
    pub fn register_fallback(
        &mut self,
        language: impl Into<String>,
        adapter: Box<dyn LanguageAdapter>,
    ) {
        let language = language.into();
        self.register(language.clone(), adapter);
        self.fallback = Some(language);
    }

    /// Builder form of [`Self::register_fallback`].
    pub fn with_fallback(
        mut self,
        language: impl Into<String>,
        adapter: Box<dyn LanguageAdapter>,
    ) -> Self {
        self.register_fallback(language, adapter);
        self
    }

    /// Mark `language` as served OUTSIDE this router by a wrapping adapter (e.g. the
    /// `MarkdownOverlay` of `markdown=builtin`): no child (in particular the fallback) is routed
    /// a path whose extension the table maps to it, so the overlay and a child never import the
    /// same file.
    pub fn reserve_language(&mut self, language: impl Into<String>) {
        self.reserved.insert(language.into());
    }

    /// The fallback route's language, if one is registered.
    pub fn fallback(&self) -> Option<&str> {
        self.fallback.as_deref()
    }

    /// Registered language names, sorted.
    pub fn languages(&self) -> Vec<&str> {
        self.routes.keys().map(String::as_str).collect()
    }

    /// The child adapter for `language`.
    pub fn adapter_for(&self, language: &str) -> Option<&dyn LanguageAdapter> {
        self.routes.get(language).map(|r| r.adapter.as_ref())
    }

    fn route(&self, language: &str) -> Result<&dyn LanguageAdapter, String> {
        self.adapter_for(language).ok_or_else(|| {
            format!(
                "no language adapter registered for `{language}` (registered: {})",
                self.languages().join(", ")
            )
        })
    }

    fn language_of_path(&self, path: &str) -> Option<&str> {
        self.language_of_path_unscoped(path)
            .filter(|lang| self.admits(lang, path))
    }

    fn language_of_path_unscoped(&self, path: &str) -> Option<&str> {
        let file = path.rsplit('/').next().unwrap_or(path);
        if file.ends_with(".blade.php") {
            if self.routes.contains_key("html") {
                return Some("html");
            }
            return self.fallback.as_deref().filter(|lang| {
                self.adapter_for(lang)
                    .is_some_and(|adapter| adapter.language_for_path(path).is_some())
            });
        }
        if self.routes.contains_key("config")
            && (matches!(
                file,
                "Dockerfile"
                    | "Makefile"
                    | "GNUmakefile"
                    | ".env.example"
                    | ".gitignore"
                    | ".editorconfig"
            ) || file.starts_with("Dockerfile."))
        {
            return Some("config");
        }
        if let Some(lang) = file
            .rsplit_once('.')
            .and_then(|(_, ext)| self.extensions.get(ext))
        {
            if self.routes.contains_key(lang) {
                return Some(lang.as_str());
            }
            if lang == "javascript" && self.routes.contains_key("typescript") {
                return Some("typescript");
            }
        }
        self.claimed_by_child(path)
    }

    /// Paths the extension table does not route (custom globs, exact file names such as the text
    /// adapter's `flow.txt`, case variants): the registered child claiming the path itself, the
    /// [fallback](Self::register_fallback) last. An extension the table gives to a registered or
    /// [reserved](Self::reserve_language) language stays with that language whatever its case.
    fn claimed_by_child(&self, path: &str) -> Option<&str> {
        fn claims<'a>((lang, r): (&'a String, &Routed), path: &str) -> Option<&'a str> {
            r.adapter
                .language_for_path(path)
                .is_some()
                .then_some(lang.as_str())
        }
        let file = path.rsplit('/').next().unwrap_or(path);
        let owner = file
            .rsplit_once('.')
            .and_then(|(_, ext)| self.extensions.get(&ext.to_ascii_lowercase()))
            .filter(|lang| self.routes.contains_key(*lang) || self.reserved.contains(*lang));
        if let Some(owner) = owner {
            return self
                .routes
                .get_key_value(owner)
                .and_then(|route| claims(route, path));
        }
        let fallback = self.fallback.as_deref();
        self.routes
            .iter()
            .filter(|(lang, _)| Some(lang.as_str()) != fallback)
            .find_map(|route| claims(route, path))
            .or_else(|| {
                fallback
                    .and_then(|f| self.routes.get_key_value(f))
                    .and_then(|route| claims(route, path))
            })
    }

    /// Only the fallback-owned part of the fallback route's own `import_repo`: a container is
    /// kept when no specific route already imported its path (`claimed`) and
    /// [`Self::language_of_path`] assigns it to the fallback.
    fn fallback_part(&self, mut part: Snapshot, claimed: &BTreeSet<String>) -> Snapshot {
        let Some(fallback) = self.fallback.as_deref() else {
            return part;
        };
        part.containers.retain(|_, c| {
            !claimed.contains(&c.path_meta) && self.language_of_path(&c.path_meta) == Some(fallback)
        });
        let kept = &part.containers;
        part.symbols
            .retain(|_, sv| kept.contains_key(&sv.container_id));
        part
    }

    /// The sub-snapshot a single-language child sees: only `language`'s containers and symbols,
    /// every `CrossLangContract` edge stripped (all intra-language refs kept intact).
    pub fn language_slice(snapshot: &Snapshot, language: &str) -> Snapshot {
        let containers = snapshot
            .containers
            .iter()
            .filter(|(_, c)| c.language == language)
            .map(|(id, c)| (id.clone(), c.clone()))
            .collect();
        let symbols = snapshot
            .symbols
            .iter()
            .filter(|(_, sv)| sv.language == language)
            .map(|(id, sv)| (id.clone(), strip_contract_edges(sv)))
            .collect();
        Snapshot {
            snapshot_id: snapshot.snapshot_id.clone(),
            symbols,
            containers,
        }
    }

    /// [`Self::language_slice`] without the copy when `snapshot` already IS that slice: every
    /// container and symbol is of `language` and no symbol carries a `CrossLangContract` edge or
    /// a schema suffix. A single-language closure slice (the common case) is then handed to the
    /// child by reference instead of being cloned on every `analyze_symbol` / `validate_scoped`
    /// / `compute_derived_writes` call.
    pub fn language_view<'a>(
        snapshot: &'a Snapshot,
        language: &str,
    ) -> std::borrow::Cow<'a, Snapshot> {
        let native = snapshot.containers.values().all(|c| c.language == language)
            && snapshot.symbols.values().all(|sv| {
                sv.language == language
                    && !sv.contract.surface.contains(cross_lang::SCHEMA_MARKER)
                    && sv
                        .refs
                        .iter()
                        .all(|e| e.kind != EdgeKind::CrossLangContract)
            });
        if native {
            std::borrow::Cow::Borrowed(snapshot)
        } else {
            std::borrow::Cow::Owned(Self::language_slice(snapshot, language))
        }
    }

    /// `slice` (one validator's view) plus the files of OTHER languages that `adapter` reports
    /// its `ids` read at compile time ([`LanguageAdapter::validation_referenced_paths`], e.g.
    /// Rust `include_str!` targets): each live container of `overlay_snapshot` at such a path is
    /// projected through its OWN route and added as a synthetic `text` input
    /// ([`crate::adapter::materialize_validation_inputs`]). The adapter is only asked when
    /// `overlay_snapshot` holds a file the slice lacks, so a single-language snapshot never pays
    /// for the extra round trip.
    fn with_validation_inputs<'a>(
        &self,
        overlay_snapshot: &Snapshot,
        adapter: &dyn LanguageAdapter,
        slice: std::borrow::Cow<'a, Snapshot>,
        ids: &BTreeSet<SymbolId>,
    ) -> (std::borrow::Cow<'a, Snapshot>, Vec<Diagnostic>) {
        let present: BTreeSet<String> = slice
            .containers
            .values()
            .map(|container| container.path_meta.clone())
            .collect();
        let mut slice = slice;
        let diags = crate::adapter::inject_referenced_validation_inputs(
            &mut slice,
            overlay_snapshot,
            adapter,
            ids,
            |container| !present.contains(&container.path_meta),
            &|cid: &ContainerId| self.project_container(overlay_snapshot, cid),
        );
        (slice, diags)
    }

    /// Merge per-language snapshots into one polyglot snapshot, rejecting any duplicate
    /// `container_id`, `symbol_id` or container `path_meta`; then link every cross-language
    /// contract and recompute `snapshot_id`.
    pub fn merge_language_snapshots(parts: Vec<(String, Snapshot)>) -> Result<Snapshot, String> {
        let mut merged = Snapshot::default();
        let mut paths: BTreeMap<String, String> = BTreeMap::new();
        for (lang, part) in parts {
            for (cid, c) in part.containers {
                if let Some(owner) = paths.insert(c.path_meta.clone(), lang.clone()) {
                    return Err(format!(
                        "polyglot import: path `{}` imported by both `{owner}` and `{lang}`",
                        c.path_meta
                    ));
                }
                if merged.containers.insert(cid.clone(), c).is_some() {
                    return Err(format!(
                        "polyglot import: duplicate container_id `{cid}` (from `{lang}`)"
                    ));
                }
            }
            for (sid, sv) in part.symbols {
                if merged.symbols.insert(sid.clone(), sv).is_some() {
                    return Err(format!(
                        "polyglot import: duplicate symbol_id `{sid}` (from `{lang}`)"
                    ));
                }
            }
        }
        cross_lang::link_all_contract_edges(&mut merged);
        merged.compute_id();
        Ok(merged)
    }

    /// Select files before calling a route that supports partial import.
    pub fn set_import_path_discovery(&mut self, language: &str, discover: DiscoverImportPaths) {
        if let Some(route) = self.routes.get_mut(language) {
            route.discover_import_paths = Some(discover);
        }
    }
}

/// `sv` as its native adapter knows it: no `CrossLangContract` edges, no schema suffix on the
/// contract (`version_hash` is recomputed when the contract changes, like a native import).
fn strip_contract_edges(sv: &SymbolVersion) -> SymbolVersion {
    let has_edges = sv
        .refs
        .iter()
        .any(|e| e.kind == EdgeKind::CrossLangContract);
    let has_suffix = sv.contract.surface.contains(cross_lang::SCHEMA_MARKER);
    if !has_edges && !has_suffix {
        return sv.clone();
    }
    let mut out = sv.clone();
    out.refs.retain(|e| e.kind != EdgeKind::CrossLangContract);
    if has_suffix {
        out.contract = cross_lang::strip_schema_suffix(&sv.contract);
        out.rehash();
    }
    out
}

fn router_diag(symbol_id: &str, message: String) -> Diagnostic {
    Diagnostic {
        symbol_id: symbol_id.to_string(),
        line: 1,
        message,
        suggestion: Some(
            "register an adapter for this language (sace-mcp --adapter <lang>=<cmd>)".into(),
        ),
    }
}

impl LanguageAdapter for RouterAdapter {
    fn language(&self) -> &str {
        match self.routes.keys().next() {
            Some(only) if self.routes.len() == 1 => only,
            _ => &self.label,
        }
    }

    fn soundness_mode(&self) -> SoundnessMode {
        if !self.routes.is_empty()
            && self
                .routes
                .values()
                .all(|r| r.mode == SoundnessMode::StaticSound)
        {
            SoundnessMode::StaticSound
        } else {
            SoundnessMode::DynamicPartial
        }
    }

    fn compute_derived_writes(
        &self,
        snapshot: &Snapshot,
        writes: &BTreeMap<SymbolId, SymbolVersion>,
    ) -> BTreeMap<SymbolId, SymbolVersion> {
        let mut by_lang: BTreeMap<&str, BTreeMap<SymbolId, SymbolVersion>> = BTreeMap::new();
        for (sid, sv) in writes {
            by_lang
                .entry(sv.language.as_str())
                .or_default()
                .insert(sid.clone(), strip_contract_edges(sv));
        }
        let mut out = BTreeMap::new();
        for (lang, lang_writes) in by_lang {
            if let Some(child) = self.adapter_for(lang) {
                let slice = Self::language_view(snapshot, lang);
                for (sid, mut derived) in child.compute_derived_writes(&slice, &lang_writes) {
                    // Derived writes keep the contract edges their stored version carries.
                    if let Some(prev) = writes.get(&sid).or_else(|| snapshot.symbols.get(&sid)) {
                        derived.refs.extend(
                            prev.refs
                                .iter()
                                .filter(|e| e.kind == EdgeKind::CrossLangContract)
                                .cloned(),
                        );
                    }
                    derived.contract =
                        cross_lang::contract_with_schema(&derived, &derived.contract);
                    derived.rehash();
                    out.insert(sid, derived);
                }
            }
        }
        out
    }

    fn classify_compat(&self, old: &Contract, new: &Contract) -> CompatClass {
        if old.language != new.language {
            return CompatClass::Breaking;
        }
        let (old_native, new_native) = (
            cross_lang::strip_schema_suffix(old),
            cross_lang::strip_schema_suffix(new),
        );
        let native = self
            .adapter_for(&old.language)
            .map_or(CompatClass::Unknown, |child| {
                child.classify_compat(&old_native, &new_native)
            });
        // Same native contract but a different cross-language schema: the wire shape changed.
        if native == CompatClass::Identical && old.contract_hash != new.contract_hash {
            CompatClass::Breaking
        } else {
            native
        }
    }

    fn impacted(&self, snapshot: &Snapshot, target: &SymbolId) -> BTreeSet<SymbolId> {
        let mut out = cross_lang::contract_impacted(snapshot, target);
        let child = snapshot
            .symbols
            .get(target)
            .and_then(|t| self.adapter_for(&t.language).map(|c| (c, &t.language)));
        if let Some((child, lang)) = child {
            out.extend(child.impacted(&Self::language_view(snapshot, lang), target));
        } else {
            // Unknown language: conservative reverse-edge + structural-child scan.
            for (sid, sv) in snapshot.live_symbols() {
                if sv.parent_id.as_ref() == Some(target)
                    || sv
                        .refs
                        .iter()
                        .any(|e| &e.to == target && e.kind != EdgeKind::Unresolved)
                {
                    out.insert(sid.clone());
                }
            }
        }
        out.remove(target);
        out
    }

    fn validation_auxiliary_files(&self) -> Vec<String> {
        self.routes
            .values()
            .flat_map(|route| route.adapter.known_validation_auxiliary_files())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }

    /// Union over the routes, each asked with its own validation view and its own symbols.
    fn validation_referenced_paths(
        &self,
        snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for (lang, route) in &self.routes {
            let ids: BTreeSet<SymbolId> = to_check
                .iter()
                .filter(|id| {
                    snapshot
                        .symbols
                        .get(*id)
                        .is_some_and(|sv| sv.language == *lang)
                })
                .cloned()
                .collect();
            if ids.is_empty() {
                continue;
            }
            let auxiliary = route.adapter.validation_auxiliary_files();
            out.extend(
                route.adapter.validation_referenced_paths(
                    &validation_view(snapshot, lang, &auxiliary),
                    &ids,
                ),
            );
        }
        out
    }

    fn validate_scoped(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> Result<(), Vec<Diagnostic>> {
        self.validate_scoped_with_hints(
            overlay_snapshot,
            to_check,
            crate::adapter::ValidationHints::default(),
        )
    }

    fn validate_scoped_with_hints(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
        hints: crate::adapter::ValidationHints,
    ) -> Result<(), Vec<Diagnostic>> {
        let mut diags: Vec<Diagnostic> = Vec::new();
        let mut groups: BTreeMap<&str, BTreeSet<SymbolId>> = BTreeMap::new();
        for sid in to_check {
            let Some(sv) = overlay_snapshot.symbols.get(sid) else {
                continue;
            };
            if !self.routes.contains_key(&sv.language) {
                diags.push(router_diag(
                    sid,
                    format!(
                        "symbol language `{}` has no registered adapter (registered: {}); refusing to approve it unchecked",
                        sv.language,
                        self.languages().join(", ")
                    ),
                ));
                continue;
            }
            if sv.alive
                && let Some(ctr) = overlay_snapshot.containers.get(&sv.container_id)
                && ctr.language != sv.language
            {
                diags.push(router_diag(
                    sid,
                    format!(
                        "symbol language `{}` does not match its container `{}` language `{}`",
                        sv.language, ctr.container_id, ctr.language
                    ),
                ));
                continue;
            }
            groups
                .entry(sv.language.as_str())
                .or_default()
                .insert(sid.clone());
        }
        for (lang, route) in &self.routes {
            let mut ids = groups.remove(lang.as_str()).unwrap_or_default();
            let base_count = ids.len();
            let auxiliary = if ids.is_empty() {
                route.adapter.known_validation_auxiliary_files()
            } else {
                route.adapter.validation_auxiliary_files()
            };
            if !auxiliary.is_empty() {
                ids.extend(
                    to_check
                        .iter()
                        .filter(|id| {
                            overlay_snapshot
                                .symbols
                                .get(*id)
                                .and_then(|sv| overlay_snapshot.containers.get(&sv.container_id))
                                .is_some_and(|c| {
                                    crate::adapter::matches_validation_auxiliary_file(
                                        &c.path_meta,
                                        &auxiliary,
                                    )
                                })
                        })
                        .cloned(),
                );
            }
            if ids.is_empty() {
                continue;
            }
            let route_hints = crate::adapter::ValidationHints {
                direct_packages_only: hints.direct_packages_only
                    && ids.len() == base_count
                    && base_count == to_check.len(),
                advisory: hints.advisory,
            };
            let slice = validation_view(overlay_snapshot, lang, &auxiliary);
            let (slice, input_diags) =
                self.with_validation_inputs(overlay_snapshot, route.adapter.as_ref(), slice, &ids);
            if !input_diags.is_empty() {
                diags.extend(input_diags);
                continue;
            }
            if let Err(more) = route
                .adapter
                .validate_scoped_with_hints(&slice, &ids, route_hints)
            {
                diags.extend(more);
            }
        }
        if let Err(more) = cross_lang::validate_cross_lang_contracts(overlay_snapshot, to_check) {
            diags.extend(more);
        }
        if diags.is_empty() { Ok(()) } else { Err(diags) }
    }

    fn project_container(
        &self,
        snapshot: &Snapshot,
        container_id: &ContainerId,
    ) -> Result<ProjectedContainer, String> {
        let ctr = snapshot
            .containers
            .get(container_id)
            .ok_or_else(|| format!("container `{container_id}` not found"))?;
        let child = self.route(&ctr.language)?;
        child.project_container(&Self::language_view(snapshot, &ctr.language), container_id)
    }

    fn splice_policy(&self, language: &str) -> SplicePolicy {
        self.route(language)
            .map_or(SplicePolicy::default(), |child| {
                child.splice_policy(language)
            })
    }

    fn analyze_symbol(
        &self,
        overlay_snapshot: &Snapshot,
        symbol: &SymbolVersion,
    ) -> Result<(BTreeSet<DependencyEdge>, Contract), String> {
        self.analyze_symbol_with_doc(overlay_snapshot, symbol)
            .map(|a| (a.refs, a.contract))
    }

    fn analyze_symbol_with_doc(
        &self,
        overlay_snapshot: &Snapshot,
        symbol: &SymbolVersion,
    ) -> Result<crate::adapter::SymbolAnalysis, String> {
        let child = self.route(&symbol.language)?;
        let slice = Self::language_view(overlay_snapshot, &symbol.language);
        let mut analysis = child.analyze_symbol_with_doc(&slice, &strip_contract_edges(symbol))?;
        // Cross-language directives and boundary lines are scanned on the symbol as it will be
        // stored: with the doc and the contract the child just re-extracted from the body (a
        // stale doc or contract must never decide a binding).
        let stale_doc = analysis.doc.as_ref().filter(|d| **d != symbol.doc);
        let fresh: std::borrow::Cow<'_, SymbolVersion> =
            if stale_doc.is_some() || analysis.contract != symbol.contract {
                let mut s = symbol.clone();
                if let Some(doc) = stale_doc {
                    s.doc.clone_from(doc);
                }
                s.contract.clone_from(&analysis.contract);
                std::borrow::Cow::Owned(s)
            } else {
                std::borrow::Cow::Borrowed(symbol)
            };
        analysis
            .refs
            .retain(|e| e.kind != EdgeKind::CrossLangContract);
        analysis
            .refs
            .extend(cross_lang::extract_contract_edges(overlay_snapshot, &fresh));
        // Angular templates: from the child's FRESH refs (never the stored, pre-edit ones).
        let angular = cross_lang::angular::template_edges(overlay_snapshot, &analysis.refs);
        analysis.refs.extend(angular);
        analysis.contract = cross_lang::contract_with_schema(&fresh, &analysis.contract);
        Ok(analysis)
    }

    fn parse_symbol(&self, body: &str) -> Result<ParsedSymbol, String> {
        match self.routes.values().next() {
            Some(only) if self.routes.len() == 1 => only.adapter.parse_symbol(body),
            _ => Err(format!(
                "polyglot router ({}) needs the target language: use parse_symbol_in_language",
                self.languages().join(", ")
            )),
        }
    }

    fn parse_symbol_in_language(&self, language: &str, body: &str) -> Result<ParsedSymbol, String> {
        self.route(language)?
            .parse_symbol_in_language(language, body)
    }

    /// Every specific route imports first; the fallback route (if any) last, keeping only the
    /// files no specific route imported or owns (see [`Self::register_fallback`]).
    fn import_repo(&self, repo_root: &str) -> Result<Snapshot, String> {
        let fallback = self.fallback.as_deref();
        let discovery = self
            .routes
            .iter()
            .filter(|(lang, _)| Some(lang.as_str()) != fallback)
            .find_map(|(_, route)| route.discover_import_paths);
        let candidates = discovery
            .map(|discover| discover(repo_root))
            .transpose()?
            .flatten();
        let mut parts = Vec::new();
        for (lang, r) in &self.routes {
            if Some(lang.as_str()) == fallback {
                continue;
            }
            let imported = if let Some(paths) = candidates
                .as_deref()
                .filter(|_| r.discover_import_paths.is_some())
            {
                let selected: Vec<_> = paths
                    .iter()
                    .filter(|path| self.language_of_path(path) == Some(lang.as_str()))
                    .cloned()
                    .collect();
                r.adapter.import_files(repo_root, &selected)
            } else {
                r.adapter.import_repo(repo_root)
            };
            let part = imported.map_err(|e| format!("`{lang}` import_repo failed: {e}"))?;
            parts.push((lang.clone(), self.scoped_part(lang, part)));
        }
        if let Some((lang, r)) = fallback.and_then(|f| self.routes.get_key_value(f)) {
            let claimed: BTreeSet<String> = parts
                .iter()
                .flat_map(|(_, p)| p.containers.values().map(|c| c.path_meta.clone()))
                .collect();
            let fallback_paths;
            let candidates = if let Some(paths) = candidates.as_deref() {
                Some(paths)
            } else if let Some(discover) = r.discover_import_paths {
                fallback_paths = discover(repo_root)?;
                fallback_paths.as_deref()
            } else {
                None
            };
            let imported = if let Some(paths) = candidates {
                let selected: Vec<_> = paths
                    .iter()
                    .filter(|path| {
                        !claimed.contains(path.as_str())
                            && self.language_of_path(path) == Some(lang.as_str())
                    })
                    .cloned()
                    .collect();
                r.adapter.import_files(repo_root, &selected)
            } else {
                r.adapter.import_repo(repo_root)
            };
            let part = imported.map_err(|e| format!("`{lang}` import_repo failed: {e}"))?;
            parts.push((
                lang.clone(),
                self.scoped_part(lang, self.fallback_part(part, &claimed)),
            ));
        }
        Self::merge_language_snapshots(parts)
    }

    fn import_files(&self, repo_root: &str, rel_paths: &[String]) -> Result<Snapshot, String> {
        let mut by_lang: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        for p in rel_paths {
            if let Some(lang) = self.language_of_path(p) {
                by_lang.entry(lang).or_default().push(p.clone());
            }
        }
        let mut parts = Vec::new();
        for (lang, paths) in by_lang {
            let part = self
                .route(lang)?
                .import_files(repo_root, &paths)
                .map_err(|e| format!("`{lang}` import_files failed: {e}"))?;
            parts.push((lang.to_string(), part));
        }
        Self::merge_language_snapshots(parts)
    }

    fn language_for_path(&self, path: &str) -> Option<String> {
        self.language_of_path(path).map(ToString::to_string)
    }

    fn finalize_contract(&self, symbol: &SymbolVersion, contract: &Contract) -> Contract {
        let native = self.adapter_for(&symbol.language).map_or_else(
            || cross_lang::strip_schema_suffix(contract),
            |child| {
                child.finalize_contract(
                    &strip_contract_edges(symbol),
                    &cross_lang::strip_schema_suffix(contract),
                )
            },
        );
        cross_lang::contract_with_schema(symbol, &native)
    }

    fn analysis_seed_patterns(&self, symbol: &SymbolVersion) -> Vec<String> {
        let mut out = cross_lang::contract_peer_patterns(symbol);
        if let Some(child) = self.adapter_for(&symbol.language) {
            out.extend(child.analysis_seed_patterns(symbol));
        }
        out
    }

    fn local_analysis(
        &self,
        symbol: &SymbolVersion,
        container: &sace_model::Container,
    ) -> Option<crate::adapter::LocalAnalysis> {
        self.adapter_for(&symbol.language)
            .and_then(|child| child.local_analysis(symbol, container))
    }

    fn module_requests(&self, symbol: &SymbolVersion) -> Vec<String> {
        self.adapter_for(&symbol.language)
            .map_or_else(Vec::new, |child| child.module_requests(symbol))
    }

    fn link_partial_import(
        &self,
        context: &Snapshot,
        partial: &mut Snapshot,
    ) -> Result<(), String> {
        self.link_partial_import_at(context, partial, None)
    }

    fn link_partial_import_at(
        &self,
        context: &Snapshot,
        partial: &mut Snapshot,
        repo_root: Option<&std::path::Path>,
    ) -> Result<(), String> {
        // Resolve contract edges of the re-imported symbols against `context + partial` (the
        // partial wins), so a consumer whose producer was not re-imported keeps its edge.
        let mut view = context.clone();
        let paths: BTreeSet<&str> = partial
            .containers
            .values()
            .map(|container| container.path_meta.as_str())
            .collect();
        // Hide old containers before taking language views. A file can change its route
        // between imports, so the replacement can belong to a different language.
        view.containers.retain(|id, container| {
            !partial.containers.contains_key(id) && !paths.contains(container.path_meta.as_str())
        });
        view.symbols.retain(|id, symbol| {
            view.containers.contains_key(&symbol.container_id) && !partial.symbols.contains_key(id)
        });

        let mut linked_parts = Vec::new();
        for (language, route) in &self.routes {
            let mut part = Self::language_view(partial, language).into_owned();
            if part.containers.is_empty() && part.symbols.is_empty() {
                continue;
            }
            route
                .adapter
                .link_partial_import_at(&Self::language_view(&view, language), &mut part, repo_root)
                .map_err(|error| format!("`{language}` link_partial_import failed: {error}"))?;
            linked_parts.push(part);
        }
        for part in linked_parts {
            partial.containers.extend(part.containers);
            partial.symbols.extend(part.symbols);
        }
        view.containers.extend(partial.containers.clone());
        view.symbols.extend(partial.symbols.clone());
        for sv in partial.symbols.values_mut() {
            let mut edges = cross_lang::extract_contract_edges(&view, sv);
            edges.extend(cross_lang::angular::template_edges(&view, &sv.refs));
            let mut touched = cross_lang::set_contract_edges(sv, edges);
            let contract = cross_lang::contract_with_schema(sv, &sv.contract);
            if contract != sv.contract {
                sv.contract = contract;
                touched = true;
            }
            if touched {
                sv.rehash();
            }
        }
        partial.compute_id();
        Ok(())
    }

    fn rename_symbol_body(
        &self,
        language: &str,
        body: &str,
        old_name: &str,
        new_name: &str,
        is_definition: bool,
    ) -> Result<(String, usize), String> {
        self.route(language)?
            .rename_symbol_body(language, body, old_name, new_name, is_definition)
    }

    /// [`Self::import_files`] of one in-memory file: routed by `path` like the import, the
    /// child's partial merged the same way (cross-language contract edges, `snapshot_id`). A
    /// child that needs the file on disk reports [`InMemoryParseError::RequiresDisk`].
    fn parse_in_memory(&self, path: &str, content: &str) -> Result<Snapshot, InMemoryParseError> {
        let Some(lang) = self.language_of_path(path) else {
            return Self::merge_language_snapshots(Vec::new()).map_err(InMemoryParseError::Failed);
        };
        let part = self
            .route(lang)
            .map_err(InMemoryParseError::Failed)?
            .parse_in_memory(path, content)
            .map_err(|error| match error {
                InMemoryParseError::RequiresDisk => InMemoryParseError::RequiresDisk,
                InMemoryParseError::Failed(e) => {
                    InMemoryParseError::Failed(format!("`{lang}` import_files failed: {e}"))
                }
            })?;
        Self::merge_language_snapshots(vec![(lang.to_string(), part)])
            .map_err(InMemoryParseError::Failed)
    }

    fn is_public(&self, symbol: &SymbolVersion) -> bool {
        self.adapter_for(&symbol.language)
            .is_some_and(|child| child.is_public(symbol))
    }

    fn is_test(&self, symbol: &SymbolVersion) -> bool {
        self.adapter_for(&symbol.language)
            .is_some_and(|child| child.is_test(symbol))
    }

    fn skipped_test_markers(&self, symbol: &SymbolVersion) -> usize {
        self.adapter_for(&symbol.language)
            .map_or(0, |child| child.skipped_test_markers(symbol))
    }

    fn has_skipped_test(&self, symbol: &SymbolVersion) -> bool {
        self.adapter_for(&symbol.language)
            .is_some_and(|child| child.has_skipped_test(symbol))
    }

    /// Union over every route, so a probe finds tests of any registered language.
    fn test_probe_markers(&self) -> Vec<String> {
        self.routes
            .values()
            .flat_map(|route| route.adapter.test_probe_markers())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }

    /// Routed by the language of the moved containers (a directory `from_path` counts every
    /// container under it): one bulk move never spans languages, and the child sees its whole
    /// language slice, since callers anywhere in that language may need rewriting.
    fn plan_move_containers(
        &self,
        snapshot: &Snapshot,
        moves: &[ContainerMoveRequest],
    ) -> Result<MovePlan, String> {
        let language = move_language(snapshot.containers.values(), moves)?;
        self.route(&language)?
            .plan_move_containers(&Self::language_view(snapshot, &language), moves)
    }
}

/// The single language of every container a bulk move touches (`from_path` exact, else every
/// container under it as a directory prefix).
pub fn move_language<'a>(
    containers: impl IntoIterator<Item = &'a sace_model::Container>,
    moves: &[ContainerMoveRequest],
) -> Result<String, String> {
    if moves.is_empty() {
        return Err("plan_move_containers: `moves` is empty".into());
    }
    let paths: BTreeMap<&str, &str> = containers
        .into_iter()
        .map(|c| (c.path_meta.as_str(), c.language.as_str()))
        .collect();
    let mut languages: BTreeSet<&str> = BTreeSet::new();
    for m in moves {
        let from = m.from_path.trim_start_matches("./").trim_end_matches('/');
        let dir = format!("{from}/");
        let mut found = false;
        if let Some(language) = paths.get(from) {
            languages.insert(*language);
            found = true;
        } else {
            for (_, language) in paths
                .range(dir.as_str()..)
                .take_while(|(path, _)| path.starts_with(&dir))
            {
                languages.insert(*language);
                found = true;
            }
        }
        if !found {
            return Err(format!(
                "plan_move_containers: no container at or under `{}`",
                m.from_path
            ));
        }
    }
    match languages.len() {
        1 => Ok(languages.into_iter().next().unwrap_or_default().to_string()),
        _ => Err(format!(
            "plan_move_containers: one bulk move must stay in one language, got {}",
            languages.into_iter().collect::<Vec<_>>().join(", ")
        )),
    }
}

/// A validator sees its own language plus the files it declares as build inputs.
fn validation_view<'a>(
    snapshot: &'a Snapshot,
    language: &str,
    auxiliary: &[String],
) -> std::borrow::Cow<'a, Snapshot> {
    if auxiliary.is_empty() {
        return RouterAdapter::language_view(snapshot, language);
    }
    let inputs: BTreeSet<&str> = snapshot
        .containers
        .iter()
        .filter(|(_, c)| {
            c.language != language
                && crate::adapter::matches_validation_auxiliary_file(&c.path_meta, auxiliary)
        })
        .map(|(id, _)| id.as_str())
        .collect();
    if inputs.is_empty() {
        return RouterAdapter::language_view(snapshot, language);
    }
    let mut view = RouterAdapter::language_slice(snapshot, language);
    view.containers.extend(
        snapshot
            .containers
            .iter()
            .filter(|(id, _)| inputs.contains(id.as_str()))
            .map(|(id, container)| (id.clone(), container.clone())),
    );
    view.symbols.extend(
        snapshot
            .symbols
            .iter()
            .filter(|(_, sv)| inputs.contains(sv.container_id.as_str()))
            .map(|(id, sv)| (id.clone(), strip_contract_edges(sv))),
    );
    std::borrow::Cow::Owned(view)
}

/// Files visible to a full repository import. `None` delegates to the adapter's own discovery.
pub type DiscoverImportPaths = fn(&str) -> Result<Option<Vec<String>>, String>;

#[cfg(test)]
mod tests {
    use super::*;

    /// Minimal stand-in child adapter: only its language name matters for routing.
    #[derive(Debug)]
    struct Named(&'static str);

    impl LanguageAdapter for Named {
        fn language(&self) -> &str {
            self.0
        }
        fn soundness_mode(&self) -> SoundnessMode {
            SoundnessMode::DynamicPartial
        }
        fn compute_derived_writes(
            &self,
            _: &Snapshot,
            _: &BTreeMap<SymbolId, SymbolVersion>,
        ) -> BTreeMap<SymbolId, SymbolVersion> {
            BTreeMap::new()
        }
        fn classify_compat(&self, _: &Contract, _: &Contract) -> CompatClass {
            CompatClass::Unknown
        }
        fn impacted(&self, _: &Snapshot, _: &SymbolId) -> BTreeSet<SymbolId> {
            BTreeSet::new()
        }
        fn validate_scoped(
            &self,
            _: &Snapshot,
            _: &BTreeSet<SymbolId>,
        ) -> Result<(), Vec<Diagnostic>> {
            Ok(())
        }
        fn project_container(
            &self,
            _: &Snapshot,
            _: &ContainerId,
        ) -> Result<ProjectedContainer, String> {
            Err("unused".into())
        }
    }

    fn ctr_snapshot(paths: &[(&str, &str)]) -> Snapshot {
        let mut snap = Snapshot::default();
        for (i, (path, lang)) in paths.iter().enumerate() {
            let cid = format!("ctr_{i}");
            snap.containers.insert(
                cid.clone(),
                sace_model::Container::new(cid, *lang, "module", *path, false),
            );
        }
        snap
    }

    fn mv(from: &str, to: &str) -> ContainerMoveRequest {
        ContainerMoveRequest {
            from_path: from.into(),
            to_path: to.into(),
        }
    }

    #[test]
    fn plan_move_containers_routes_by_language_and_fails_closed() {
        let router = RouterAdapter::new()
            .with("php", Box::new(Named("php")))
            .with("rust", Box::new(Named("rust")));
        let snap = ctr_snapshot(&[
            ("app/A.php", "php"),
            ("app/B.php", "php"),
            ("src/lib.rs", "rust"),
        ]);
        // Routed to the php child, whose default reports the capability as unsupported.
        let err = router
            .plan_move_containers(&snap, &[mv("app/A.php", "app/X/A.php")])
            .unwrap_err();
        assert!(
            err.contains("`php` does not support plan_move_containers"),
            "{err}"
        );
        let err = router
            .plan_move_containers(&snap, &[mv("app", "lib")])
            .unwrap_err();
        assert!(
            err.contains("`php` does not support"),
            "directory prefix: {err}"
        );
        let err = router
            .plan_move_containers(
                &snap,
                &[mv("app/A.php", "x/A.php"), mv("src/lib.rs", "x/lib.rs")],
            )
            .unwrap_err();
        assert!(err.contains("one language"), "{err}");
        let err = router
            .plan_move_containers(&snap, &[mv("nope/Z.php", "x/Z.php")])
            .unwrap_err();
        assert!(err.contains("no container"), "{err}");
        assert!(router.plan_move_containers(&snap, &[]).is_err());
    }

    #[test]
    fn md_and_mdc_route_to_markdown_only_when_registered() {
        let bare = RouterAdapter::new().with("rust", Box::new(Named("rust")));
        assert_eq!(bare.language_for_path("README.md"), None);
        let router = bare.with("markdown", Box::new(Named("markdown")));
        for path in [
            "README.md",
            "docs/ARCHITECTURE.md",
            ".cursor/rules/rust.mdc",
            "a.b/notes.md",
        ] {
            assert_eq!(
                router.language_for_path(path).as_deref(),
                Some("markdown"),
                "{path}"
            );
        }
        assert_eq!(
            router.language_for_path("src/lib.rs").as_deref(),
            Some("rust")
        );
        assert_eq!(router.language_for_path("notes.markdown"), None);
    }

    #[test]
    fn wave1_and_js_extensions_route_when_registered() {
        let router = RouterAdapter::new()
            .with("typescript", Box::new(Named("typescript")))
            .with("php", Box::new(Named("php")))
            .with("css", Box::new(Named("css")))
            .with("html", Box::new(Named("html")))
            .with("config", Box::new(Named("config")))
            .with("sql", Box::new(Named("sql")));
        for (path, expected) in [
            ("src/app.js", "typescript"),
            ("src/App.jsx", "typescript"),
            ("src/util.mjs", "typescript"),
            ("src/cjs.cjs", "typescript"),
            ("styles/main.css", "css"),
            ("styles/theme.scss", "css"),
            ("styles/base.sass", "css"),
            ("styles/vars.less", "css"),
            ("index.html", "html"),
            ("icon.svg", "html"),
            ("resources/views/home.blade.php", "html"),
            ("app/Models/User.php", "php"),
            ("Cargo.toml", "config"),
            ("package.json", "config"),
            (".github/workflows/ci.yml", "config"),
            ("Dockerfile", "config"),
            ("Makefile", "config"),
            ("migrations/001.sql", "sql"),
        ] {
            assert_eq!(
                router.language_for_path(path).as_deref(),
                Some(expected),
                "{path}"
            );
        }
        // Without `html` registered, `.blade.php` still stays unrouted (never sent to `php`).
        let php_only = RouterAdapter::new().with("php", Box::new(Named("php")));
        assert_eq!(
            php_only.language_for_path("resources/views/home.blade.php"),
            None
        );
    }

    /// Child that claims every path with one of `exts` (any case) and whose `import_repo`
    /// returns one container + one symbol per path in `paths`, whatever their extension (a
    /// deliberately greedy fallback).
    #[derive(Debug)]
    struct Greedy {
        lang: &'static str,
        exts: &'static [&'static str],
        paths: &'static [&'static str],
    }

    impl Greedy {
        fn snapshot(&self, paths: &[&str]) -> Snapshot {
            let mut snap = Snapshot::default();
            for path in paths {
                let cid = format!("ctr_{}_{path}", self.lang);
                let mut ctr =
                    sace_model::Container::new(cid.clone(), self.lang, "file", *path, true);
                let sid = format!("sym_{}_{path}", self.lang);
                ctr.members.push(sid.clone());
                ctr.rehash();
                snap.containers.insert(cid.clone(), ctr);
                snap.symbols
                    .insert(sid.clone(), symbol(&sid, self.lang, &cid));
            }
            snap
        }
    }

    impl LanguageAdapter for Greedy {
        fn language(&self) -> &str {
            self.lang
        }
        fn soundness_mode(&self) -> SoundnessMode {
            SoundnessMode::DynamicPartial
        }
        fn compute_derived_writes(
            &self,
            _: &Snapshot,
            _: &BTreeMap<SymbolId, SymbolVersion>,
        ) -> BTreeMap<SymbolId, SymbolVersion> {
            BTreeMap::new()
        }
        fn classify_compat(&self, _: &Contract, _: &Contract) -> CompatClass {
            CompatClass::Unknown
        }
        fn impacted(&self, _: &Snapshot, _: &SymbolId) -> BTreeSet<SymbolId> {
            BTreeSet::new()
        }
        fn validate_scoped(
            &self,
            _: &Snapshot,
            _: &BTreeSet<SymbolId>,
        ) -> Result<(), Vec<Diagnostic>> {
            Ok(())
        }
        fn project_container(
            &self,
            _: &Snapshot,
            cid: &ContainerId,
        ) -> Result<ProjectedContainer, String> {
            Ok(ProjectedContainer {
                files: BTreeMap::from([(cid.clone(), self.lang.to_string())]),
                maps: BTreeMap::new(),
            })
        }
        fn import_repo(&self, _: &str) -> Result<Snapshot, String> {
            Ok(self.snapshot(self.paths))
        }
        fn import_files(&self, _: &str, rel_paths: &[String]) -> Result<Snapshot, String> {
            let paths: Vec<&str> = rel_paths.iter().map(String::as_str).collect();
            Ok(self.snapshot(&paths))
        }
        fn language_for_path(&self, path: &str) -> Option<String> {
            let ext = path.rsplit_once('.')?.1.to_ascii_lowercase();
            self.exts
                .contains(&ext.as_str())
                .then(|| self.lang.to_string())
        }
    }

    fn greedy(lang: &'static str, exts: &'static [&'static str]) -> Box<dyn LanguageAdapter> {
        Box::new(Greedy {
            lang,
            exts,
            paths: &[],
        })
    }

    fn symbol(sid: &str, lang: &str, cid: &str) -> SymbolVersion {
        let mut sv = SymbolVersion {
            symbol_id: sid.into(),
            alive: true,
            language: lang.into(),
            kind: "document".into(),
            display_name: sid.into(),
            namespace: "default".into(),
            container_id: cid.into(),
            parent_id: None,
            visibility: "public".into(),
            body: "x\n".into(),
            doc: String::new(),
            contract: Contract::new(lang, ""),
            refs: BTreeSet::new(),
            order_rank: 1024,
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

    const TEXT_EXTS: &[&str] = &[
        "rs", "toml", "md", "sql", "txt", "nix", "lean", "json", "tf",
    ];

    #[test]
    fn fallback_never_outranks_a_registered_specific_route() {
        let router = RouterAdapter::new()
            .with("rust", Box::new(Named("rust")))
            .with("config", Box::new(Named("config")))
            .with("markdown", Box::new(Named("markdown")))
            .with("sql", Box::new(Named("sql")))
            // Sorts AFTER `text`, claims `.tf` itself (no table entry): still beats the fallback.
            .with("zz_hcl", greedy("zz_hcl", &["tf"]))
            .with_fallback("text", greedy("text", TEXT_EXTS));
        for (path, expected) in [
            ("src/lib.rs", Some("rust")),
            ("Cargo.toml", Some("config")),
            ("package.json", Some("config")),
            ("Dockerfile", Some("config")),
            ("README.md", Some("markdown")),
            // A case variant of a registered language's extension never falls through to text.
            ("README.MD", None),
            ("db/001.sql", Some("sql")),
            ("infra/main.tf", Some("zz_hcl")),
            ("notes.txt", Some("text")),
            ("flake.nix", Some("text")),
            ("proofs/Commit.LEAN", Some("text")),
            ("legacy/PAYROLL.cbl", None),
            ("LICENSE", None),
        ] {
            assert_eq!(
                router.language_for_path(path).as_deref(),
                expected,
                "{path}"
            );
        }
        assert_eq!(router.fallback(), Some("text"));
        // Registration order does not matter: a specific route registered AFTER the fallback
        // still wins its extensions.
        let late = RouterAdapter::new()
            .with_fallback("text", greedy("text", TEXT_EXTS))
            .with("rust", Box::new(Named("rust")));
        assert_eq!(
            late.language_for_path("src/main.rs").as_deref(),
            Some("rust")
        );
        assert_eq!(late.language_for_path("notes.txt").as_deref(), Some("text"));
    }

    #[test]
    fn fallback_takes_known_extensions_only_without_their_adapter_or_reservation() {
        let mut router = RouterAdapter::new()
            .with("rust", Box::new(Named("rust")))
            .with_fallback("text", greedy("text", TEXT_EXTS));
        // No config / markdown adapter: the extensions the fallback claims are its own.
        assert_eq!(
            router.language_for_path("Cargo.toml").as_deref(),
            Some("text")
        );
        assert_eq!(
            router.language_for_path("docs/a.md").as_deref(),
            Some("text")
        );
        assert_eq!(
            router.language_for_path("src/lib.rs").as_deref(),
            Some("rust")
        );
        // `markdown=builtin` lives in an overlay outside the router: reserving it keeps `.md`
        // away from the fallback in every case.
        router.reserve_language("markdown");
        assert_eq!(router.language_for_path("docs/a.md"), None);
        assert_eq!(router.language_for_path("docs/A.MD"), None);
        assert_eq!(
            router.language_for_path("Cargo.toml").as_deref(),
            Some("text")
        );
    }

    #[test]
    fn fallback_yields_to_sidecar_routes_and_owns_unadapted_blade_templates() {
        let mut router = RouterAdapter::new()
            .with_fallback(
                "text",
                greedy("text", &["qnt", "swift", "vue", "svelte", "astro", "php"]),
            )
            .with("php", Box::new(Named("php")));
        for (extension, language) in [
            ("qnt", "quint"),
            ("swift", "swift"),
            ("vue", "vue"),
            ("svelte", "svelte"),
            ("astro", "astro"),
        ] {
            let path = format!("nested/file.{extension}");
            assert_eq!(router.language_for_path(&path).as_deref(), Some("text"));
            router.register(language, Box::new(Named(language)));
            assert_eq!(router.language_for_path(&path).as_deref(), Some(language));
        }
        let template = "views/index.blade.php";
        assert_eq!(router.language_for_path(template).as_deref(), Some("text"));
        router.register("html", Box::new(Named("html")));
        assert_eq!(router.language_for_path(template).as_deref(), Some("html"));
    }

    #[test]
    fn without_a_fallback_unregistered_languages_still_fail_closed() {
        let router = RouterAdapter::new().with("rust", Box::new(Named("rust")));
        assert_eq!(router.fallback(), None);
        for path in [
            "notes.txt",
            "Cargo.toml",
            "flake.nix",
            "proofs/A.lean",
            "a.tmpl",
        ] {
            assert_eq!(router.language_for_path(path), None, "{path}");
        }
        let mut snap = ctr_snapshot(&[("notes.txt", "text")]);
        let sv = symbol("sym_t", "text", "ctr_0");
        snap.symbols.insert(sv.symbol_id.clone(), sv.clone());
        let diags = router
            .validate_scoped(&snap, &BTreeSet::from(["sym_t".to_string()]))
            .unwrap_err();
        assert!(
            diags[0]
                .message
                .contains("`text` has no registered adapter"),
            "{diags:?}"
        );
        let err = router
            .project_container(&snap, &"ctr_0".to_string())
            .unwrap_err();
        assert!(
            err.contains("no language adapter registered for `text`"),
            "{err}"
        );
        assert!(router.analyze_symbol(&snap, &sv).is_err());
        assert!(router.parse_symbol_in_language("text", "x\n").is_err());

        // The same calls route once a `text` fallback is configured, while a language that
        // neither a route nor the fallback serves keeps failing closed.
        let with_text = RouterAdapter::new()
            .with("rust", Box::new(Named("rust")))
            .with_fallback("text", greedy("text", &["txt"]));
        assert!(
            with_text
                .validate_scoped(&snap, &BTreeSet::from(["sym_t".to_string()]))
                .is_ok()
        );
        let mut cobol = ctr_snapshot(&[("legacy/PAYROLL.cbl", "cobol")]);
        cobol
            .symbols
            .insert("sym_c".into(), symbol("sym_c", "cobol", "ctr_0"));
        assert!(
            with_text
                .validate_scoped(&cobol, &BTreeSet::from(["sym_c".to_string()]))
                .is_err()
        );
        assert!(
            with_text
                .project_container(&cobol, &"ctr_0".to_string())
                .is_err()
        );
        assert_eq!(with_text.language_for_path("legacy/PAYROLL.cbl"), None);
    }

    #[test]
    fn import_gives_specific_routes_priority_over_a_greedy_fallback() {
        let mut router = RouterAdapter::new()
            .with(
                "rust",
                Box::new(Greedy {
                    lang: "rust",
                    exts: &[],
                    paths: &["src/lib.rs"],
                }),
            )
            .with(
                "config",
                Box::new(Greedy {
                    lang: "config",
                    exts: &[],
                    paths: &["Cargo.toml", ".env.example"],
                }),
            )
            .with_fallback(
                "text",
                Box::new(Greedy {
                    lang: "text",
                    exts: &["rs", "toml", "example", "md", "txt", "lean"],
                    paths: &[
                        "src/lib.rs",
                        "Cargo.toml",
                        ".env.example",
                        "README.md",
                        "notes.txt",
                        "proofs/A.lean",
                        "bin/tool.exe",
                    ],
                }),
            );
        router.reserve_language("markdown");
        let snap = router.import_repo("/repo").unwrap();
        let owners: BTreeMap<&str, &str> = snap
            .containers
            .values()
            .map(|c| (c.path_meta.as_str(), c.language.as_str()))
            .collect();
        assert_eq!(
            owners,
            BTreeMap::from([
                (".env.example", "config"),
                ("Cargo.toml", "config"),
                ("notes.txt", "text"),
                ("proofs/A.lean", "text"),
                ("src/lib.rs", "rust"),
            ])
        );
        // Every symbol the fallback dropped a container for is gone with it.
        assert_eq!(snap.symbols.len(), 5);
        assert!(
            snap.symbols
                .values()
                .all(|sv| snap.containers.contains_key(&sv.container_id))
        );

        // Incremental import: the same split, path by path.
        let paths: Vec<String> = [
            "src/lib.rs",
            "Cargo.toml",
            "README.md",
            "notes.txt",
            "x.exe",
        ]
        .iter()
        .map(ToString::to_string)
        .collect();
        let part = router.import_files("/repo", &paths).unwrap();
        let owners: BTreeMap<&str, &str> = part
            .containers
            .values()
            .map(|c| (c.path_meta.as_str(), c.language.as_str()))
            .collect();
        assert_eq!(
            owners,
            BTreeMap::from([
                ("Cargo.toml", "config"),
                ("notes.txt", "text"),
                ("src/lib.rs", "rust"),
            ])
        );
    }

    #[test]
    fn path_filter_drops_refused_containers_their_symbols_and_edges_into_them() {
        let mut router = RouterAdapter::new()
            .with(
                "rust",
                Box::new(Greedy {
                    lang: "rust",
                    exts: &["rs"],
                    paths: &["src/lib.rs", "vendor/dep.rs"],
                }),
            )
            .with_fallback(
                "text",
                Box::new(Greedy {
                    lang: "text",
                    exts: &["txt"],
                    paths: &["notes.txt", "vendor/notes.txt"],
                }),
            );
        let unscoped = router.import_repo("/repo").unwrap();
        assert_eq!(unscoped.containers.len(), 4);
        router.set_path_filter(Arc::new(|_lang: &str, path: &str| {
            !path.starts_with("vendor/")
        }));
        let snap = router.import_repo("/repo").unwrap();
        let paths: BTreeSet<&str> = snap
            .containers
            .values()
            .map(|c| c.path_meta.as_str())
            .collect();
        assert_eq!(paths, BTreeSet::from(["notes.txt", "src/lib.rs"]));
        assert_eq!(snap.symbols.len(), 2);
        // A refused path routes nowhere: never re-imported, no container can be created there.
        assert_eq!(router.language_for_path("vendor/dep.rs"), None);
        assert_eq!(
            router.language_for_path("src/main.rs").as_deref(),
            Some("rust")
        );
        let files = router
            .import_files("/repo", &["vendor/dep.rs".into(), "src/lib.rs".into()])
            .unwrap();
        assert_eq!(files.containers.len(), 1);
    }

    #[test]
    fn scoped_part_removes_edges_to_dropped_symbols() {
        let mut router = RouterAdapter::new();
        router.set_path_filter(Arc::new(|_: &str, path: &str| path != "b.rs"));
        let mut part = Greedy {
            lang: "rust",
            exts: &[],
            paths: &[],
        }
        .snapshot(&["a.rs", "b.rs"]);
        let target = "sym_rust_b.rs".to_string();
        for sv in part.symbols.values_mut() {
            if sv.symbol_id != target {
                sv.refs.insert(DependencyEdge {
                    to: target.clone(),
                    kind: EdgeKind::Calls,
                });
            }
        }
        let scoped = router.scoped_part("rust", part);
        assert_eq!(scoped.symbols.len(), 1);
        assert!(scoped.symbols.values().all(|sv| sv.refs.is_empty()));
    }

    /// What [`Includer::validate_scoped`] saw: non-Rust path -> (language, kind, text).
    type SeenInputs = Arc<std::sync::Mutex<BTreeMap<String, (String, String, String)>>>;

    /// Stand-in Rust validator: each `include:<path>` line is a compile-time input; its
    /// `validate_scoped` records the non-Rust files of the view it is handed.
    #[derive(Debug)]
    struct Includer {
        seen: SeenInputs,
    }

    impl LanguageAdapter for Includer {
        fn language(&self) -> &'static str {
            "rust"
        }
        fn soundness_mode(&self) -> SoundnessMode {
            SoundnessMode::StaticSound
        }
        fn compute_derived_writes(
            &self,
            _: &Snapshot,
            _: &BTreeMap<SymbolId, SymbolVersion>,
        ) -> BTreeMap<SymbolId, SymbolVersion> {
            BTreeMap::new()
        }
        fn classify_compat(&self, _: &Contract, _: &Contract) -> CompatClass {
            CompatClass::Unknown
        }
        fn impacted(&self, _: &Snapshot, _: &SymbolId) -> BTreeSet<SymbolId> {
            BTreeSet::new()
        }
        fn validation_referenced_paths(
            &self,
            snapshot: &Snapshot,
            _: &BTreeSet<SymbolId>,
        ) -> BTreeSet<String> {
            snapshot
                .symbols
                .values()
                .filter(|sv| sv.language == "rust")
                .flat_map(|sv| sv.body.lines())
                .filter_map(|line| line.strip_prefix("include:"))
                .map(str::to_string)
                .collect()
        }
        fn validate_scoped(
            &self,
            overlay_snapshot: &Snapshot,
            _: &BTreeSet<SymbolId>,
        ) -> Result<(), Vec<Diagnostic>> {
            let mut seen = self.seen.lock().unwrap();
            for c in overlay_snapshot
                .containers
                .values()
                .filter(|c| c.language != "rust")
            {
                let text: String = overlay_snapshot
                    .symbols
                    .values()
                    .filter(|sv| sv.container_id == c.container_id)
                    .map(|sv| sv.body.as_str())
                    .collect();
                seen.insert(
                    c.path_meta.clone(),
                    (c.language.clone(), c.kind.clone(), text),
                );
            }
            Ok(())
        }
        fn project_container(
            &self,
            _: &Snapshot,
            _: &ContainerId,
        ) -> Result<ProjectedContainer, String> {
            Err("unused".into())
        }
    }

    /// Stand-in CSS adapter whose projection is NOT a plain concatenation of its rule bodies.
    #[derive(Debug)]
    struct Css;

    impl LanguageAdapter for Css {
        fn language(&self) -> &'static str {
            "css"
        }
        fn soundness_mode(&self) -> SoundnessMode {
            SoundnessMode::DynamicPartial
        }
        fn compute_derived_writes(
            &self,
            _: &Snapshot,
            _: &BTreeMap<SymbolId, SymbolVersion>,
        ) -> BTreeMap<SymbolId, SymbolVersion> {
            BTreeMap::new()
        }
        fn classify_compat(&self, _: &Contract, _: &Contract) -> CompatClass {
            CompatClass::Unknown
        }
        fn impacted(&self, _: &Snapshot, _: &SymbolId) -> BTreeSet<SymbolId> {
            BTreeSet::new()
        }
        fn validate_scoped(
            &self,
            _: &Snapshot,
            _: &BTreeSet<SymbolId>,
        ) -> Result<(), Vec<Diagnostic>> {
            Ok(())
        }
        fn project_container(
            &self,
            snapshot: &Snapshot,
            container_id: &ContainerId,
        ) -> Result<ProjectedContainer, String> {
            let ctr = snapshot
                .containers
                .get(container_id)
                .ok_or_else(|| "missing container".to_string())?;
            let mut rules: Vec<&SymbolVersion> = snapshot
                .symbols
                .values()
                .filter(|sv| sv.container_id == *container_id && sv.alive)
                .collect();
            rules.sort_by_key(|sv| sv.order_rank);
            let text = rules
                .iter()
                .map(|sv| sv.body.trim_end())
                .collect::<Vec<_>>()
                .join("\n/* -- */\n");
            Ok(ProjectedContainer {
                files: BTreeMap::from([(ctr.path_meta.clone(), text)]),
                maps: BTreeMap::new(),
            })
        }
    }

    #[test]
    fn validate_scoped_projects_referenced_assets_through_their_own_adapter() {
        let seen = SeenInputs::default();
        let router = RouterAdapter::new()
            .with(
                "rust",
                Box::new(Includer {
                    seen: Arc::clone(&seen),
                }),
            )
            .with("css", Box::new(Css));
        let mut snap = ctr_snapshot(&[
            ("src/lib.rs", "rust"),
            ("assets/style.css", "css"),
            ("assets/unused.css", "css"),
            ("assets/gone.css", "css"),
        ]);
        let mut lib = symbol("sym_lib", "rust", "ctr_0");
        lib.body =
            "include:src/../assets/style.css\ninclude:assets/gone.css\ninclude:../../outside.css\n"
                .into();
        lib.rehash();
        let mut first = symbol("sym_a", "css", "ctr_1");
        first.body = ".a {}\n".into();
        first.order_rank = 1;
        first.rehash();
        let mut second = symbol("sym_b", "css", "ctr_1");
        second.body = ".b {}\n".into();
        second.order_rank = 2;
        second.rehash();
        let unused = symbol("sym_unused", "css", "ctr_2");
        let gone = symbol("sym_gone", "css", "ctr_3").deleted();
        for sv in [lib, first, second, unused, gone] {
            snap.symbols.insert(sv.symbol_id.clone(), sv);
        }
        router
            .validate_scoped(&snap, &BTreeSet::from(["sym_lib".to_string()]))
            .unwrap();
        let seen = seen.lock().unwrap();
        assert_eq!(
            seen.get("assets/style.css"),
            Some(&(
                "text".to_string(),
                crate::adapter::VALIDATION_INPUT_KIND.to_string(),
                ".a {}\n/* -- */\n.b {}".to_string()
            )),
            "the CSS file reaches the Rust validator as its own adapter projects it: {seen:?}"
        );
        assert!(!seen.contains_key("assets/unused.css"), "{seen:?}");
        assert!(
            !seen.contains_key("assets/gone.css"),
            "a deleted file stays absent (the validator fails closed on it): {seen:?}"
        );
        assert_eq!(seen.len(), 1, "{seen:?}");
    }

    #[test]
    fn validation_paths_never_escape_the_repo_root() {
        use crate::adapter::normalize_validation_path as norm;
        assert_eq!(
            norm("crates/x/src/../assets/a.txt").as_deref(),
            Some("crates/x/assets/a.txt")
        );
        assert_eq!(norm("./a\\b.txt").as_deref(), Some("a/b.txt"));
        assert_eq!(norm("src/../../outside.txt"), None);
        assert_eq!(norm("/etc/passwd"), None);
        assert_eq!(norm("C:/x.txt"), None);
        assert_eq!(norm(".."), None);
    }

    /// The router forwards every capability hook to the child owning the symbol's language (or
    /// the path), so no capability is silently dropped by routing.
    #[test]
    fn capability_hooks_are_routed_to_the_owning_child() {
        use crate::adapter::test_support::{VocabAdapter, symbol};

        /// Parses `*.mem` in memory into one container holding `content` as one symbol.
        struct Mem;
        impl LanguageAdapter for Mem {
            fn language(&self) -> &'static str {
                "mem"
            }
            fn soundness_mode(&self) -> SoundnessMode {
                SoundnessMode::DynamicPartial
            }
            fn compute_derived_writes(
                &self,
                _: &Snapshot,
                _: &BTreeMap<SymbolId, SymbolVersion>,
            ) -> BTreeMap<SymbolId, SymbolVersion> {
                BTreeMap::new()
            }
            fn classify_compat(&self, _: &Contract, _: &Contract) -> CompatClass {
                CompatClass::Unknown
            }
            fn impacted(&self, _: &Snapshot, _: &SymbolId) -> BTreeSet<SymbolId> {
                BTreeSet::new()
            }
            fn validate_scoped(
                &self,
                _: &Snapshot,
                _: &BTreeSet<SymbolId>,
            ) -> Result<(), Vec<Diagnostic>> {
                Ok(())
            }
            fn project_container(
                &self,
                _: &Snapshot,
                _: &ContainerId,
            ) -> Result<ProjectedContainer, String> {
                Err(String::new())
            }
            fn language_for_path(&self, path: &str) -> Option<String> {
                std::path::Path::new(path)
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("mem"))
                    .then(|| "mem".to_string())
            }
            fn parse_in_memory(
                &self,
                path: &str,
                content: &str,
            ) -> Result<Snapshot, InMemoryParseError> {
                if content.is_empty() {
                    return Err(InMemoryParseError::Failed("empty".into()));
                }
                let mut sv = symbol("", content);
                sv.language = "mem".into();
                sv.container_id = format!("ctr_{path}");
                sv.rehash();
                let mut container =
                    sace_model::Container::new(sv.container_id.clone(), "mem", "file", path, false);
                container.members.push(sv.symbol_id.clone());
                container.rehash();
                Ok(Snapshot::from_maps(
                    BTreeMap::from([(sv.symbol_id.clone(), sv)]),
                    BTreeMap::from([(container.container_id.clone(), container)]),
                ))
            }
        }

        let router = RouterAdapter::new()
            .with("toy", Box::new(VocabAdapter::default()))
            .with("mem", Box::new(Mem));
        let public = symbol("visible", "@@check @@skip @@skip body");
        assert!(router.is_public(&public));
        assert!(router.is_test(&public));
        assert_eq!(router.skipped_test_markers(&public), 2);
        assert!(router.has_skipped_test(&public));
        assert_eq!(router.test_probe_markers(), vec!["@@check".to_string()]);
        // An unrouted language recognizes nothing.
        let mut stray = public.clone();
        stray.language = "nobody".into();
        assert!(!router.is_public(&stray));
        assert!(!router.is_test(&stray));
        assert_eq!(router.skipped_test_markers(&stray), 0);

        let parsed = router
            .parse_in_memory("a/b.mem", "x")
            .expect("routed parse");
        assert_eq!(parsed.containers.len(), 1);
        assert_eq!(parsed.symbols.len(), 1);
        let merged = RouterAdapter::merge_language_snapshots(vec![(
            "mem".into(),
            Mem.parse_in_memory("a/b.mem", "x").expect("child"),
        )])
        .expect("merge");
        assert_eq!(parsed, merged);
        assert!(matches!(
            router.parse_in_memory("a/b.mem", ""),
            Err(InMemoryParseError::Failed(e)) if e.contains("`mem` import_files failed")
        ));
        // The toy child keeps the default: the router reports it needs disk.
        let toy_router = RouterAdapter::new()
            .with("toy", Box::new(VocabAdapter::default()))
            .with_extension("toy", "toy");
        assert_eq!(
            toy_router.parse_in_memory("x.toy", "body"),
            Err(InMemoryParseError::RequiresDisk)
        );
        // A path no child owns imports nothing, exactly like `import_files`.
        let none = router.parse_in_memory("x.unknown", "body").expect("empty");
        assert!(none.containers.is_empty() && none.symbols.is_empty());
    }
}
