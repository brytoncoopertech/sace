//! [`MarkdownOverlay`]: Markdown on top of any code adapter (usually the polyglot
//! `RouterAdapter`), with the Markdown half always seeing the FULL snapshot.
//!
//! A plain `RouterAdapter` child only ever receives its own language's slice, so a doc could
//! never resolve `` `CommitEngine` `` or `[commit.rs](crates/sace-engine/src/commit.rs)`. This
//! wrapper routes every Markdown symbol / container to [`MarkdownAdapter`] with the whole
//! snapshot and everything else to `inner`, unchanged. Markdown bodies never reach the router's
//! `@sace-contract` directive scan (prose mentioning the directive is not a contract binding).

use crate::MarkdownAdapter;
use crate::model::{LANGUAGE, is_markdown_path};
use sace_engine::{
    CompatClass, ContainerMoveRequest, LanguageAdapter, MovePlan, ParsedSymbol, PathFilter,
    SoundnessMode, SplicePolicy, SymbolAnalysis, scope_snapshot,
};
use sace_model::{
    ContainerId, Contract, DependencyEdge, Diagnostic, ProjectedContainer, Snapshot, SymbolId,
    SymbolVersion,
};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// The cross-language contract directive keyword scanned by the polyglot router.
const DIRECTIVE: &str = "@sace-contract";

/// See the module docs.
pub struct MarkdownOverlay {
    inner: Option<Box<dyn LanguageAdapter>>,
    md: MarkdownAdapter,
    /// The repo's path scope (`sace.toml` `[repo] exclude` / per-adapter scope, #142), applied
    /// to Markdown exactly as the inner router applies it to code.
    path_filter: Option<PathFilter>,
}

impl fmt::Debug for MarkdownOverlay {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MarkdownOverlay")
            .field(
                "inner",
                &self.inner.as_ref().map(|i| i.language().to_string()),
            )
            .field("md", &self.md)
            .field("path_filter", &self.path_filter.is_some())
            .finish()
    }
}

impl MarkdownOverlay {
    /// Markdown over `inner` (e.g. a `RouterAdapter` of the code languages).
    pub fn new(inner: Box<dyn LanguageAdapter>, md: MarkdownAdapter) -> Self {
        Self {
            inner: Some(inner),
            md,
            path_filter: None,
        }
    }

    /// Markdown only (no code adapter).
    pub fn markdown_only(md: MarkdownAdapter) -> Self {
        Self {
            inner: None,
            md,
            path_filter: None,
        }
    }

    /// Never import, or route to Markdown, a path `filter(LANGUAGE, path)` refuses (the same
    /// filter the inner router was given).
    #[must_use]
    pub fn with_path_filter(mut self, filter: PathFilter) -> Self {
        self.path_filter = Some(filter);
        self
    }

    fn admits(&self, path: &str) -> bool {
        self.path_filter
            .as_ref()
            .is_none_or(|filter| filter(LANGUAGE, path))
    }

    /// `docs` without the containers the path filter refuses.
    fn scoped(&self, docs: Snapshot) -> Snapshot {
        match &self.path_filter {
            None => docs,
            Some(filter) => scope_snapshot(filter, LANGUAGE, docs),
        }
    }

    pub fn markdown(&self) -> &MarkdownAdapter {
        &self.md
    }

    pub fn inner(&self) -> Option<&dyn LanguageAdapter> {
        self.inner.as_deref()
    }

    fn inner_or_err(&self, what: &str) -> Result<&dyn LanguageAdapter, String> {
        self.inner
            .as_deref()
            .ok_or_else(|| format!("{what}: only Markdown is registered (no code adapter)"))
    }

    fn is_md_symbol(snapshot: &Snapshot, sid: &SymbolId) -> bool {
        snapshot
            .symbols
            .get(sid)
            .is_some_and(|sv| sv.language == LANGUAGE)
    }

    /// `snapshot` as the inner (code) adapter must see it: without the Markdown symbols whose text
    /// mentions `@sace-contract` (README examples would otherwise bind as real producers /
    /// consumers in the router's cross-language contract index). Borrowed when there are none.
    fn code_view(snapshot: &Snapshot) -> Cow<'_, Snapshot> {
        let hide = |sv: &SymbolVersion| {
            sv.language == LANGUAGE && (sv.body.contains(DIRECTIVE) || sv.doc.contains(DIRECTIVE))
        };
        if !snapshot.symbols.values().any(hide) {
            return Cow::Borrowed(snapshot);
        }
        let mut view = snapshot.clone();
        view.symbols.retain(|_, sv| !hide(sv));
        Cow::Owned(view)
    }

    fn merge(code: Snapshot, docs: Snapshot) -> Result<Snapshot, String> {
        let mut merged = code;
        let paths: BTreeSet<String> = merged
            .containers
            .values()
            .map(|c| c.path_meta.clone())
            .collect();
        for (cid, c) in docs.containers {
            if paths.contains(&c.path_meta) {
                return Err(format!(
                    "import: path `{}` imported by both a code adapter and markdown",
                    c.path_meta
                ));
            }
            if merged.containers.insert(cid.clone(), c).is_some() {
                return Err(format!("import: duplicate container_id `{cid}` (markdown)"));
            }
        }
        for (sid, sv) in docs.symbols {
            if merged.symbols.insert(sid.clone(), sv).is_some() {
                return Err(format!("import: duplicate symbol_id `{sid}` (markdown)"));
            }
        }
        merged.compute_id();
        Ok(merged)
    }
}

impl LanguageAdapter for MarkdownOverlay {
    fn language(&self) -> &str {
        self.inner
            .as_deref()
            .map_or(LANGUAGE, LanguageAdapter::language)
    }

    fn soundness_mode(&self) -> SoundnessMode {
        SoundnessMode::DynamicPartial
    }

    fn compute_derived_writes(
        &self,
        snapshot: &Snapshot,
        writes: &BTreeMap<SymbolId, SymbolVersion>,
    ) -> BTreeMap<SymbolId, SymbolVersion> {
        let mut out = BTreeMap::new();
        if let Some(inner) = self.inner.as_deref() {
            let code: BTreeMap<SymbolId, SymbolVersion> = writes
                .iter()
                .filter(|(_, sv)| sv.language != LANGUAGE)
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            if !code.is_empty() {
                out.extend(inner.compute_derived_writes(&Self::code_view(snapshot), &code));
            }
        }
        for (sid, sv) in self.md.compute_derived_writes(snapshot, writes) {
            out.entry(sid).or_insert(sv);
        }
        out
    }

    fn classify_compat(&self, old: &Contract, new: &Contract) -> CompatClass {
        match self.inner.as_deref() {
            Some(inner) if old.language != LANGUAGE || new.language != LANGUAGE => {
                inner.classify_compat(old, new)
            }
            _ => self.md.classify_compat(old, new),
        }
    }

    fn impacted(&self, snapshot: &Snapshot, target: &SymbolId) -> BTreeSet<SymbolId> {
        let mut out = self.md.impacted(snapshot, target);
        if !Self::is_md_symbol(snapshot, target)
            && let Some(inner) = self.inner.as_deref()
        {
            out.extend(inner.impacted(&Self::code_view(snapshot), target));
        }
        out.remove(target);
        out
    }

    fn validation_auxiliary_files(&self) -> Vec<String> {
        self.inner
            .as_deref()
            .map_or_else(Vec::new, LanguageAdapter::validation_auxiliary_files)
    }

    fn known_validation_auxiliary_files(&self) -> Vec<String> {
        self.inner
            .as_deref()
            .map_or_else(Vec::new, LanguageAdapter::known_validation_auxiliary_files)
    }

    fn validation_referenced_paths(
        &self,
        snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> BTreeSet<String> {
        let code: BTreeSet<SymbolId> = to_check
            .iter()
            .filter(|sid| !Self::is_md_symbol(snapshot, sid))
            .cloned()
            .collect();
        if code.is_empty() {
            return BTreeSet::new();
        }
        self.inner.as_deref().map_or_else(BTreeSet::new, |inner| {
            inner.validation_referenced_paths(&Self::code_view(snapshot), &code)
        })
    }

    fn validate_scoped(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
    ) -> Result<(), Vec<Diagnostic>> {
        self.validate_scoped_with_hints(
            overlay_snapshot,
            to_check,
            sace_engine::ValidationHints::default(),
        )
    }

    fn validate_scoped_with_hints(
        &self,
        overlay_snapshot: &Snapshot,
        to_check: &BTreeSet<SymbolId>,
        hints: sace_engine::ValidationHints,
    ) -> Result<(), Vec<Diagnostic>> {
        let (md, code): (BTreeSet<SymbolId>, BTreeSet<SymbolId>) = to_check
            .iter()
            .cloned()
            .partition(|sid| Self::is_md_symbol(overlay_snapshot, sid));
        let mut diags = Vec::new();
        if !md.is_empty()
            && let Err(d) = self.md.validate_scoped(overlay_snapshot, &md)
        {
            diags.extend(d);
        }
        if !code.is_empty() {
            match self.inner.as_deref() {
                Some(inner) => {
                    let mut view = Self::code_view(overlay_snapshot);
                    diags.extend(markdown_validation_inputs(
                        &self.md,
                        inner,
                        overlay_snapshot,
                        &mut view,
                        &code,
                    ));
                    let inner_hints = sace_engine::ValidationHints {
                        direct_packages_only: hints.direct_packages_only && md.is_empty(),
                        advisory: hints.advisory,
                    };
                    if let Err(d) = inner.validate_scoped_with_hints(&view, &code, inner_hints) {
                        diags.extend(d);
                    }
                }
                None => {
                    for sid in &code {
                        if let Some(sv) = overlay_snapshot.symbols.get(sid)
                            && sv.alive
                        {
                            diags.push(Diagnostic {
                                symbol_id: sid.clone(),
                                line: 1,
                                message: format!(
                                    "symbol language `{}` has no registered adapter (only markdown); refusing to approve it unchecked",
                                    sv.language
                                ),
                                suggestion: Some("register an adapter for this language (sace-mcp --adapter <lang>=<cmd>)".into()),
                            });
                        }
                    }
                }
            }
        }
        if diags.is_empty() { Ok(()) } else { Err(diags) }
    }

    fn project_container(
        &self,
        snapshot: &Snapshot,
        container_id: &ContainerId,
    ) -> Result<ProjectedContainer, String> {
        let is_md = snapshot
            .containers
            .get(container_id)
            .is_some_and(|c| c.language == LANGUAGE);
        if is_md {
            self.md.project_container(snapshot, container_id)
        } else {
            self.inner_or_err("project_container")?
                .project_container(snapshot, container_id)
        }
    }

    fn splice_policy(&self, language: &str) -> SplicePolicy {
        if language == LANGUAGE {
            self.md.splice_policy(language)
        } else {
            self.inner
                .as_deref()
                .map_or(SplicePolicy::default(), |inner| {
                    inner.splice_policy(language)
                })
        }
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
    ) -> Result<SymbolAnalysis, String> {
        if symbol.language == LANGUAGE {
            self.md.analyze_symbol_with_doc(overlay_snapshot, symbol)
        } else {
            self.inner_or_err("analyze_symbol")?
                .analyze_symbol_with_doc(&Self::code_view(overlay_snapshot), symbol)
        }
    }

    fn plan_move_containers(
        &self,
        snapshot: &Snapshot,
        moves: &[ContainerMoveRequest],
    ) -> Result<MovePlan, String> {
        let language = sace_engine::router::move_language(snapshot.containers.values(), moves)?;
        if language == LANGUAGE {
            self.md.plan_move_containers(snapshot, moves)
        } else {
            self.inner_or_err("plan_move_containers")?
                .plan_move_containers(snapshot, moves)
        }
    }

    fn parse_symbol(&self, body: &str) -> Result<ParsedSymbol, String> {
        match self.inner.as_deref() {
            Some(inner) => inner.parse_symbol(body),
            None => self.md.parse_symbol(body),
        }
    }

    fn parse_symbol_in_language(&self, language: &str, body: &str) -> Result<ParsedSymbol, String> {
        if language == LANGUAGE {
            self.md.parse_symbol(body)
        } else {
            self.inner_or_err("parse_symbol")?
                .parse_symbol_in_language(language, body)
        }
    }

    fn import_repo(&self, repo_root: &str) -> Result<Snapshot, String> {
        let paths = crate::discover(std::path::Path::new(repo_root))?;
        let selected: Vec<_> = paths.into_iter().filter(|path| self.admits(path)).collect();
        let docs = self.scoped(self.md.import_files(repo_root, &selected)?);
        let Some(inner) = self.inner.as_deref() else {
            return Ok(docs);
        };
        let code = inner.import_repo(repo_root)?;
        let mut merged = Self::merge(code, docs)?;
        // Second pass: doc -> code edges need the code symbols.
        self.md
            .relink(&mut merged, None, Some(std::path::Path::new(repo_root)));
        Ok(merged)
    }

    fn import_files(&self, repo_root: &str, rel_paths: &[String]) -> Result<Snapshot, String> {
        let (mut md, code): (Vec<String>, Vec<String>) =
            rel_paths.iter().cloned().partition(|p| is_markdown_path(p));
        md.retain(|p| self.admits(p));
        let docs = self.md.import_files(repo_root, &md)?;
        match self.inner.as_deref() {
            Some(inner) if !code.is_empty() => {
                Self::merge(inner.import_files(repo_root, &code)?, docs)
            }
            _ => Ok(docs),
        }
    }

    /// Mirrors [`Self::import_files`] of the one path: Markdown in memory, code through the
    /// inner adapter's own `parse_in_memory` (which may require disk).
    fn parse_in_memory(
        &self,
        path: &str,
        content: &str,
    ) -> Result<Snapshot, sace_engine::InMemoryParseError> {
        let markdown = is_markdown_path(path);
        let docs = if markdown && self.admits(path) {
            MarkdownAdapter::import_in_memory(path, content)
        } else {
            MarkdownAdapter::import_in_memory("", "")
        };
        match self.inner.as_deref() {
            Some(inner) if !markdown => Self::merge(inner.parse_in_memory(path, content)?, docs)
                .map_err(sace_engine::InMemoryParseError::Failed),
            _ => Ok(docs),
        }
    }

    fn is_public(&self, symbol: &SymbolVersion) -> bool {
        match self.inner.as_deref() {
            Some(inner) if symbol.language != LANGUAGE => inner.is_public(symbol),
            _ => self.md.is_public(symbol),
        }
    }

    fn is_test(&self, symbol: &SymbolVersion) -> bool {
        match self.inner.as_deref() {
            Some(inner) if symbol.language != LANGUAGE => inner.is_test(symbol),
            _ => self.md.is_test(symbol),
        }
    }

    fn skipped_test_markers(&self, symbol: &SymbolVersion) -> usize {
        match self.inner.as_deref() {
            Some(inner) if symbol.language != LANGUAGE => inner.skipped_test_markers(symbol),
            _ => self.md.skipped_test_markers(symbol),
        }
    }

    fn test_probe_markers(&self) -> Vec<String> {
        let mut markers: BTreeSet<String> = self.md.test_probe_markers().into_iter().collect();
        if let Some(inner) = self.inner.as_deref() {
            markers.extend(inner.test_probe_markers());
        }
        markers.into_iter().collect()
    }

    fn language_for_path(&self, path: &str) -> Option<String> {
        if is_markdown_path(path) {
            self.admits(path).then(|| LANGUAGE.to_string())
        } else {
            self.inner
                .as_deref()
                .and_then(|i| i.language_for_path(path))
        }
    }

    fn finalize_contract(&self, symbol: &SymbolVersion, contract: &Contract) -> Contract {
        match self.inner.as_deref() {
            Some(inner) if symbol.language != LANGUAGE => inner.finalize_contract(symbol, contract),
            _ => contract.clone(),
        }
    }

    fn analysis_seed_patterns(&self, symbol: &SymbolVersion) -> Vec<String> {
        match self.inner.as_deref() {
            Some(inner) if symbol.language != LANGUAGE => inner.analysis_seed_patterns(symbol),
            Some(_) => self.md.analysis_seed_patterns(symbol),
            None => Vec::new(),
        }
    }

    fn local_analysis(
        &self,
        symbol: &SymbolVersion,
        container: &sace_model::Container,
    ) -> Option<sace_engine::adapter::LocalAnalysis> {
        if symbol.language == LANGUAGE {
            self.md.local_analysis(symbol, container)
        } else {
            self.inner.as_deref()?.local_analysis(symbol, container)
        }
    }

    fn module_requests(&self, symbol: &SymbolVersion) -> Vec<String> {
        match self.inner.as_deref() {
            Some(inner) if symbol.language != LANGUAGE => inner.module_requests(symbol),
            Some(_) => self.md.module_requests(symbol),
            None => Vec::new(),
        }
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
        if let Some(inner) = self.inner.as_deref() {
            // The code half links against the code view; Markdown never reaches the router.
            let mut code_part = partial.clone();
            code_part.symbols.retain(|_, sv| sv.language != LANGUAGE);
            code_part.containers.retain(|_, c| c.language != LANGUAGE);
            inner.link_partial_import_at(&Self::code_view(context), &mut code_part, repo_root)?;
            partial.containers.extend(code_part.containers);
            partial.symbols.extend(code_part.symbols);
        }
        self.md.link_partial_import(context, partial)
    }

    fn rename_symbol_body(
        &self,
        language: &str,
        body: &str,
        old_name: &str,
        new_name: &str,
        is_definition: bool,
    ) -> Result<(String, usize), String> {
        if language == LANGUAGE {
            self.md
                .rename_symbol_body(language, body, old_name, new_name, is_definition)
        } else {
            self.inner_or_err("rename_symbol_body")?.rename_symbol_body(
                language,
                body,
                old_name,
                new_name,
                is_definition,
            )
        }
    }
}

/// Markdown files the code validator reads at compile time (e.g. a crate's
/// `#![doc = include_str!("../README.md")]`): Markdown is served here, not by a router route, so
/// the router could not project them. Each referenced, live Markdown container is materialized
/// into `view` as a synthetic `text` validation input projected by the Markdown adapter, through
/// the same [`sace_engine::adapter::inject_referenced_validation_inputs`] the router uses.
fn markdown_validation_inputs(
    md: &MarkdownAdapter,
    inner: &dyn LanguageAdapter,
    snapshot: &Snapshot,
    view: &mut Cow<'_, Snapshot>,
    code: &BTreeSet<SymbolId>,
) -> Vec<Diagnostic> {
    sace_engine::adapter::inject_referenced_validation_inputs(
        view,
        snapshot,
        inner,
        code,
        |container| container.language == LANGUAGE,
        &|cid: &ContainerId| md.project_container(snapshot, cid),
    )
}

#[cfg(test)]
mod move_tests {
    use super::MarkdownOverlay;
    use crate::MarkdownAdapter;
    use sace_engine::{ContainerMoveRequest, LanguageAdapter, RouterAdapter};
    use sace_model::{Container, Snapshot};

    #[test]
    fn move_planning_uses_the_owning_adapter_and_rejects_mixed_directories() {
        let router = RouterAdapter::new();
        // A bare router has no Rust route, so its error identifies the delegation target.
        let mut snapshot = Snapshot::default();
        for (language, path) in [("rust", "src/lib.rs"), ("markdown", "src/README.md")] {
            let id = language.to_string();
            snapshot.containers.insert(
                id.clone(),
                Container::new(id, language, "file", path, false),
            );
        }
        let request = |from: &str| {
            [ContainerMoveRequest {
                from_path: from.into(),
                to_path: "next".into(),
            }]
        };
        let rust_error = router
            .plan_move_containers(&snapshot, &request("src/lib.rs"))
            .unwrap_err();
        let markdown = MarkdownAdapter::new();
        let md_error = markdown
            .plan_move_containers(&snapshot, &request("src/README.md"))
            .unwrap_err();
        let overlay = MarkdownOverlay::new(Box::new(router), markdown);
        assert_eq!(
            overlay
                .plan_move_containers(&snapshot, &request("src/lib.rs"))
                .unwrap_err(),
            rust_error
        );
        assert_eq!(
            overlay
                .plan_move_containers(&snapshot, &request("src/README.md"))
                .unwrap_err(),
            md_error
        );
        assert!(
            overlay
                .plan_move_containers(&snapshot, &request("src/"))
                .unwrap_err()
                .contains("one language")
        );
    }
}
