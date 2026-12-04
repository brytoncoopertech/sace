//! Rust bulk file moves. Keep declarations attached to their original owner when a file
//! leaves its normal module directory, using `#[path]` to express the new physical layout.

use crate::model::Snapshot;
use crate::model::SnapshotExt as _;
use crate::resolve::{ModKey, flatten_use, manifest_lib_name, module_key_for_path};
use proc_macro2::Span;
use sace_engine::{
    ContainerMoveRequest, ContainerRename, DynamicStringWarning, ExternalFileEdit, FileRewrite,
    MovePlan, SymbolRewrite,
};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::path::Path;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

/// One move request (`from_path` may be a directory prefix).
type MoveRequest = ContainerMoveRequest;
/// The plan handed back to the engine.
type Plan = MovePlan;
type Rename = ContainerRename;
type Rewrite = FileRewrite;
type ExternalEdit = ExternalFileEdit;
type Warning = DynamicStringWarning;

/// A 1-based source line as the plan's `u32` line field (saturating).
fn line_u32(line: usize) -> u32 {
    u32::try_from(line).unwrap_or(u32::MAX)
}

fn normal_path(path: &str) -> Result<&str, String> {
    let path = path.trim_start_matches("./").trim_end_matches('/');
    if !crate::includes::is_safe_relative(path) || path.contains(['\\', '\0']) {
        return Err(format!("invalid repo-relative Rust move path: `{path}`"));
    }
    Ok(path)
}

fn expand(
    paths: &BTreeSet<&str>,
    moves: &[MoveRequest],
) -> Result<BTreeMap<String, String>, String> {
    if moves.is_empty() {
        return Err("plan_move_containers: moves is empty".into());
    }
    let mut renames = BTreeMap::new();
    let mut destinations = BTreeSet::new();
    for request in moves {
        let from = normal_path(&request.from_path)?;
        let to = normal_path(&request.to_path)?;
        let prefix = format!("{from}/");
        let expanded: Vec<(&str, String)> = if paths.contains(from) {
            vec![(from, to.to_string())]
        } else {
            paths
                .range(prefix.as_str()..)
                .map_while(|path| {
                    path.strip_prefix(&prefix)
                        .map(|tail| (*path, format!("{to}/{tail}")))
                })
                .collect()
        };
        if expanded.is_empty() {
            return Err(format!("no Rust container at or under `{from}`"));
        }
        for (old, new) in expanded {
            if !crate::import::is_rs_path(old) || !crate::import::is_rs_path(&new) {
                return Err(format!("Rust moves require .rs files: `{old}` -> `{new}`"));
            }
            if paths.contains(new.as_str()) || !destinations.insert(new.clone()) {
                return Err(format!(
                    "a container already exists or would be created at `{new}`"
                ));
            }
            if renames.insert(old.to_string(), new).is_some() {
                return Err(format!("Rust container `{old}` is moved twice"));
            }
        }
    }
    Ok(renames)
}

fn parent(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
}

fn join(dir: &str, name: &str) -> String {
    if dir.is_empty() {
        name.to_string()
    } else {
        format!("{dir}/{name}")
    }
}

fn module_dir(path: &str) -> &str {
    match path.rsplit('/').next() {
        Some("lib.rs" | "main.rs" | "mod.rs") => parent(path),
        _ => path.trim_end_matches(".rs"),
    }
}

fn module_dir_for(path: &str, explicit_path: bool) -> &str {
    if explicit_path {
        parent(path)
    } else {
        module_dir(path)
    }
}

fn normalize(dir: &str, rel: &str) -> Option<String> {
    if rel.starts_with(['/', '\\']) || rel.contains(':') {
        return None;
    }
    let mut parts = Vec::new();
    let rel = rel.replace('\\', "/");
    for part in dir.split('/').chain(rel.split('/')) {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            part => parts.push(part),
        }
    }
    Some(parts.join("/"))
}

fn relative(dir: &str, path: &str) -> String {
    let dir: Vec<&str> = dir.split('/').filter(|p| !p.is_empty()).collect();
    let path: Vec<&str> = path.split('/').collect();
    let shared = dir.iter().zip(&path).take_while(|(a, b)| a == b).count();
    std::iter::repeat_n("..", dir.len() - shared)
        .chain(path[shared..].iter().copied())
        .collect::<Vec<_>>()
        .join("/")
}

fn default_candidates(dir: &str, name: &str) -> [String; 2] {
    [
        join(dir, &format!("{name}.rs")),
        join(dir, &format!("{name}/mod.rs")),
    ]
}

fn path_attribute(item: &syn::ItemMod) -> Option<(&syn::Attribute, &syn::LitStr)> {
    item.attrs.iter().find_map(|attr| {
        let meta = attr.meta.require_name_value().ok()?;
        if !meta.path.is_ident("path") {
            return None;
        }
        let syn::Expr::Lit(expr) = &meta.value else {
            return None;
        };
        let syn::Lit::Str(lit) = &expr.lit else {
            return None;
        };
        Some((attr, lit))
    })
}

fn declaration_target(
    file: &str,
    inline: &[String],
    name: &str,
    attr: Option<&str>,
    paths: &BTreeSet<&str>,
    explicit_path: bool,
) -> Option<String> {
    if let Some(rel) = attr {
        return normalize(&attribute_dir(file, inline, explicit_path), rel)
            .filter(|path| paths.contains(path.as_str()));
    }
    let dir = scope_dir(file, inline, explicit_path);
    default_candidates(&dir, name)
        .into_iter()
        .find(|path| paths.contains(path.as_str()))
}

fn scope_dir(file: &str, inline: &[String], explicit_path: bool) -> String {
    inline.iter().fold(
        module_dir_for(file, explicit_path).to_string(),
        |dir, name| join(&dir, name),
    )
}

fn attribute_dir(file: &str, inline: &[String], explicit_path: bool) -> String {
    if inline.is_empty() {
        parent(file).to_string()
    } else {
        scope_dir(file, inline, explicit_path)
    }
}

#[derive(Clone)]
struct Declaration {
    file: String,
    inline: Vec<String>,
    old_name: String,
    new_name: String,
    old_has_attr: bool,
}

struct ModuleDeclarations<'a> {
    file: &'a str,
    explicit_path: bool,
    paths: &'a BTreeSet<&'a str>,
    renames: &'a BTreeMap<String, String>,
    parents: &'a mut BTreeMap<String, Declaration>,
    explicit_targets: &'a mut BTreeSet<String>,
    inline: Vec<String>,
    ambiguous: &'a mut BTreeSet<String>,
}

impl<'ast> Visit<'ast> for ModuleDeclarations<'_> {
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let name = item.ident.to_string();
        if let Some((_, items)) = &item.content {
            self.inline.push(name);
            for item in items {
                self.visit_item(item);
            }
            self.inline.pop();
            return;
        }
        let attr = path_attribute(item).map(|(_, lit)| lit.value());
        if let Some(target) = declaration_target(
            self.file,
            &self.inline,
            &name,
            attr.as_deref(),
            self.paths,
            self.explicit_path,
        ) {
            let old_has_attr = attr.is_some();
            if old_has_attr {
                self.explicit_targets.insert(target.clone());
            }
            let new_name = if attr.is_none() {
                self.renames
                    .get(&target)
                    .and_then(|dest| module_key_for_path(dest).path.pop())
                    .unwrap_or_else(|| name.clone())
            } else {
                name.clone()
            };
            let declaration = Declaration {
                file: self.file.to_string(),
                inline: self.inline.clone(),
                old_name: name,
                new_name,
                old_has_attr,
            };
            if self.parents.insert(target.clone(), declaration).is_some() {
                self.ambiguous.insert(target);
            }
        }
    }
}

fn will_have_explicit_path(
    file: &str,
    parents: &BTreeMap<String, Declaration>,
    renames: &BTreeMap<String, String>,
    paths: &BTreeSet<&str>,
    memo: &mut BTreeMap<String, bool>,
    depth: usize,
) -> bool {
    if let Some(&cached) = memo.get(file) {
        return cached;
    }
    if depth > 128 {
        return false;
    }
    let Some(decl) = parents.get(file) else {
        memo.insert(file.to_string(), false);
        return false;
    };
    let explicit = if decl.old_has_attr {
        true
    } else {
        let parent_explicit =
            will_have_explicit_path(&decl.file, parents, renames, paths, memo, depth + 1);
        let parent_output = renames.get(&decl.file).map_or_else(
            || paths.get(decl.file.as_str()).copied().unwrap_or(&decl.file),
            String::as_str,
        );
        let target_output = renames
            .get(file)
            .map_or_else(|| paths.get(file).copied().unwrap_or(file), String::as_str);
        let uses_default = default_candidates(
            &scope_dir(parent_output, &decl.inline, parent_explicit),
            &decl.new_name,
        )
        .iter()
        .any(|candidate| candidate == target_output);
        !uses_default
    };
    memo.insert(file.to_string(), explicit);
    explicit
}

fn module_keys(
    file: &str,
    parents: &BTreeMap<String, Declaration>,
    renames: &BTreeMap<String, String>,
    depth: usize,
) -> Result<(ModKey, ModKey), String> {
    if depth > 128 {
        return Err(format!(
            "Rust module declarations form a cycle or exceed 128 levels at `{file}`"
        ));
    }
    if let Some(decl) = parents.get(file) {
        let (mut old, mut new) = module_keys(&decl.file, parents, renames, depth + 1)?;
        old.path.extend(decl.inline.iter().cloned());
        new.path.extend(decl.inline.iter().cloned());
        old.path.push(decl.old_name.clone());
        new.path.push(decl.new_name.clone());
        Ok((old, new))
    } else {
        let old = module_key_for_path(file);
        let new = module_key_for_path(renames.get(file).map_or(file, String::as_str));
        Ok((old, new))
    }
}

struct Workspace<'a> {
    paths: BTreeSet<&'a str>,
    renames: BTreeMap<String, String>,
    parents: BTreeMap<String, Declaration>,
    old_explicit_path: BTreeSet<String>,
    new_explicit_path: BTreeSet<String>,
    modules: BTreeMap<ModKey, ModKey>,
    crates: BTreeMap<String, Option<String>>,
}

impl Workspace<'_> {
    fn moved(&self, path: &str) -> &str {
        self.renames.get(path).map_or_else(
            || self.paths.get(path).copied().unwrap_or_default(),
            String::as_str,
        )
    }

    fn rewrite_path(
        &self,
        parts: &[String],
        old: &ModKey,
        new: &ModKey,
        allow_local: bool,
    ) -> Option<Vec<String>> {
        let first = parts.first()?;
        let supers = parts.iter().take_while(|p| *p == "super").count();
        let (prefix, consumed, external) = match first.as_str() {
            "crate" => (Vec::new(), 1, None),
            "self" => (old.path.clone(), 1, None),
            "super" => (
                old.path
                    .get(..old.path.len().checked_sub(supers)?)?
                    .to_vec(),
                supers,
                None,
            ),
            name => {
                let mut child = old.clone();
                child.path.push(name.to_string());
                if allow_local && self.modules.contains_key(&child) {
                    (old.path.clone(), 0, None)
                } else {
                    (Vec::new(), 1, Some(self.crates.get(name)?.as_ref()?))
                }
            }
        };
        let krate = external.map_or(old.krate.as_str(), String::as_str);
        let mut full = prefix;
        full.extend_from_slice(&parts[consumed..]);
        let (replacement, tail) = (0..=full.len())
            .rev()
            .find_map(|len| {
                self.modules
                    .get(&ModKey {
                        krate: krate.to_string(),
                        path: full[..len].to_vec(),
                    })
                    .map(|key| (key, &full[len..]))
            })
            .map_or_else(|| (None, full.as_slice()), |(key, tail)| (Some(key), tail));
        if replacement.is_none() && (supers == 0 && first != "self" || old == new) {
            return None;
        }
        if replacement.is_some_and(|key| key.krate != krate) {
            return None;
        }
        let mut out = vec![external.map_or("crate", |_| first).to_string()];
        if let Some(key) = replacement {
            out.extend(key.path.iter().cloned());
        }
        out.extend_from_slice(tail);
        (out != parts).then_some(out)
    }
}

struct Edit {
    range: Range<usize>,
    text: String,
}

struct Source<'a> {
    workspace: &'a Workspace<'a>,
    path: &'a str,
    old: ModKey,
    new: ModKey,
    inline: Vec<String>,
    edits: Vec<Edit>,
    warnings: Vec<Warning>,
    name: Option<String>,
}

impl Source<'_> {
    fn replace(&mut self, span: Span, text: String) {
        self.edits.push(Edit {
            range: span.byte_range(),
            text,
        });
    }

    fn warn(&mut self, span: Span, snippet: String, reason: &'static str) {
        self.warnings.push(Warning {
            path: self.path.to_string(),
            line: line_u32(span.start().line),
            snippet,
            reason: reason.to_owned(),
        });
    }

    fn rewrite_module(&mut self, item: &syn::ItemMod) {
        let name = item.ident.to_string();
        let attr = path_attribute(item);
        let explicit = attr.map(|(_, lit)| lit.value());
        let old_explicit = self.workspace.old_explicit_path.contains(self.path);
        let Some(target) = declaration_target(
            self.path,
            &self.inline,
            &name,
            explicit.as_deref(),
            &self.workspace.paths,
            old_explicit,
        ) else {
            return;
        };
        let output = self.workspace.moved(&target);
        let file = self.workspace.moved(self.path);
        let new_explicit = self.workspace.new_explicit_path.contains(self.path);
        if output == target && file == self.path && old_explicit == new_explicit {
            return;
        }
        let Some(decl) = self.workspace.parents.get(&target) else {
            return;
        };
        let new_name = &decl.new_name;
        if new_name != &name {
            self.replace(item.ident.span(), new_name.clone());
            if self.inline.is_empty() {
                self.name = Some(new_name.clone());
            }
        }
        let uses_default =
            default_candidates(&scope_dir(file, &self.inline, new_explicit), new_name)
                .iter()
                .any(|candidate| candidate == output);
        if let Some((_, lit)) = attr {
            let dir = attribute_dir(file, &self.inline, new_explicit);
            if normalize(&dir, &lit.value()).as_deref() != Some(output) {
                self.replace(lit.span(), format!("{:?}", relative(&dir, output)));
                self.warn(
                    lit.span(),
                    lit.value(),
                    "review the updated #[path] module target",
                );
            }
        } else if !uses_default {
            let dir = attribute_dir(file, &self.inline, new_explicit);
            let start = item.span().byte_range().start;
            self.edits.push(Edit {
                range: start..start,
                text: format!("#[path = {:?}]\n", relative(&dir, output)),
            });
        }
    }
}

impl<'ast> Visit<'ast> for Source<'_> {
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        if let Some((_, items)) = &item.content {
            let name = item.ident.to_string();
            self.inline.push(name.clone());
            self.old.path.push(name.clone());
            self.new.path.push(name);
            for item in items {
                self.visit_item(item);
            }
            self.inline.pop();
            self.old.path.pop();
            self.new.path.pop();
        } else {
            self.rewrite_module(item);
        }
    }

    fn visit_vis_restricted(&mut self, vis: &'ast syn::VisRestricted) {
        // Bare `pub(crate)`, `pub(self)`, and `pub(super)` omit `in` and preserve module
        // attachment across moves; rewriting them to `pub(crate::...)` without `in` is invalid
        // Rust syntax. Only rewrite explicit `pub(in <path>)` visibilities.
        if vis.in_token.is_some() {
            self.visit_path(&vis.path);
        }
    }

    fn visit_path(&mut self, path: &'ast syn::Path) {
        let identifiers: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        // Single-segment paths include method receivers (`self`, `self.field`, `self.method()`),
        // never multi-segment `self::...` or `super::...` module paths.
        if identifiers.len() <= 1 {
            visit::visit_path(self, path);
            return;
        }
        if let Some(next) = self.workspace.rewrite_path(
            &identifiers,
            &self.old,
            &self.new,
            path.leading_colon.is_none(),
        ) {
            let unchanged = identifiers
                .iter()
                .rev()
                .zip(next.iter().rev())
                .take_while(|(a, b)| a == b)
                .count();
            let before = identifiers.len() - unchanged;
            let after = next.len() - unchanged;
            // Replace only the changed prefix, leaving generic arguments and the tail untouched.
            if before > 0
                && after > 0
                && path
                    .segments
                    .iter()
                    .take(before)
                    .all(|s| s.arguments.is_empty())
                && let (Some(first), Some(last)) =
                    (path.segments.first(), path.segments.iter().nth(before - 1))
            {
                self.edits.push(Edit {
                    range: first.ident.span().byte_range().start
                        ..last.ident.span().byte_range().end,
                    text: next[..after].join("::"),
                });
            }
        }
        visit::visit_path(self, path);
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        let mut imports = Vec::new();
        let mut globs = Vec::new();
        flatten_use(&item.tree, &mut Vec::new(), &mut imports, &mut globs);
        let mut changed = false;
        let mut entries = Vec::new();
        for (alias, path) in imports {
            let path = self
                .workspace
                .rewrite_path(&path, &self.old, &self.new, item.leading_colon.is_none())
                .map_or(path, |new| {
                    changed = true;
                    new
                });
            let name = path.join("::");
            entries.push(if path.last() == Some(&alias) {
                name
            } else {
                format!("{name} as {alias}")
            });
        }
        for path in globs {
            let path = self
                .workspace
                .rewrite_path(&path, &self.old, &self.new, item.leading_colon.is_none())
                .map_or(path, |new| {
                    changed = true;
                    new
                });
            entries.push(format!("{}::*", path.join("::")));
        }
        if changed {
            let text = if entries.len() == 1 {
                entries.join("")
            } else {
                format!("{{{}}}", entries.join(", "))
            };
            self.replace(item.tree.span(), text);
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if mac.path.get_ident().is_some_and(|name| {
            matches!(
                name.to_string().as_str(),
                "include" | "include_str" | "include_bytes"
            )
        }) {
            if let Ok(lit) = syn::parse2::<syn::LitStr>(mac.tokens.clone()) {
                let rel = lit.value();
                if let Some(target) = normalize(parent(self.path), &rel)
                    && (self.workspace.renames.contains_key(&target)
                        || self.workspace.renames.contains_key(self.path))
                {
                    self.warn(
                        lit.span(),
                        rel,
                        "include path may need updating after the Rust move",
                    );
                }
            } else if mac.tokens.to_string().contains("CARGO_MANIFEST_DIR")
                && (self.workspace.renames.contains_key(self.path)
                    || self.workspace.renames.keys().any(|from| {
                        let name = from.rsplit('/').next().unwrap_or(from);
                        mac.tokens.to_string().contains(name)
                    }))
            {
                self.warn(
                    mac.span(),
                    mac.tokens.to_string(),
                    "review the computed include path after the Rust move",
                );
            }
        }
        visit::visit_macro(self, mac);
    }
}

fn package_dir(krate: &str) -> &str {
    if krate == "src" {
        ""
    } else {
        krate.strip_suffix("/src").unwrap_or(krate)
    }
}

fn crate_names(
    modules: &BTreeSet<String>,
    root: Option<&Path>,
) -> BTreeMap<String, Option<String>> {
    let mut names = BTreeMap::new();
    for krate in modules
        .iter()
        .filter(|k| *k == "src" || k.ends_with("/src"))
    {
        let pkg = package_dir(krate);
        let name = root
            .and_then(|root| std::fs::read_to_string(root.join(pkg).join("Cargo.toml")).ok())
            .and_then(|manifest| manifest_lib_name(&manifest))
            .or_else(|| {
                (!pkg.is_empty()).then(|| pkg.rsplit('/').next().unwrap_or(pkg).replace('-', "_"))
            });
        if let Some(name) = name {
            names
                .entry(name)
                .and_modify(|key| *key = None)
                .or_insert_with(|| Some(krate.clone()));
        }
    }
    names
}

fn manifest_edits(root: Option<&Path>, renames: &BTreeMap<String, String>) -> Vec<ExternalEdit> {
    let Some(root) = root else { return Vec::new() };
    let mut dirs = BTreeSet::new();
    for old in renames.keys() {
        let mut dir = parent(old);
        loop {
            dirs.insert(dir);
            if dir.is_empty() {
                break;
            }
            dir = parent(dir);
        }
    }
    let mut edits = Vec::new();
    for dir in dirs {
        let path = join(dir, "Cargo.toml");
        let Ok(text) = std::fs::read_to_string(root.join(&path)) else {
            continue;
        };
        let mut target_section = false;
        for (i, line) in text.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with('[') {
                target_section = matches!(
                    trimmed.split('#').next().map(str::trim),
                    Some("[lib]" | "[[bin]]" | "[[example]]" | "[[test]]" | "[[bench]]")
                );
            }
            if target_section
                && let Some((key, value)) = trimmed.split_once('=')
                && key.trim() == "path"
                && let Some((start, end)) = literal_bounds(value)
                && let Some(old) = normalize(dir, &value[start + 1..end])
                && let Some(new) = renames.get(&old)
            {
                let offset = line.len() - line.trim_start().len() + key.len() + 1;
                edits.push(ExternalEdit {
                    path: path.clone(),
                    line: line_u32(i + 1),
                    before: line.to_string(),
                    after: format!(
                        "{}{}{}",
                        &line[..=(offset + start)],
                        relative(dir, new),
                        &value[end..]
                    ),
                    reason: "Cargo target source file moved".to_owned(),
                });
            }
        }
    }
    edits
}

fn literal_bounds(value: &str) -> Option<(usize, usize)> {
    let start = value.len() - value.trim_start().len();
    let quote = value.get(start..)?.chars().next()?;
    if !matches!(quote, '"' | '\'') {
        return None;
    }
    let end = start + 1 + value.get(start + 1..)?.find(quote)?;
    Some((start, end))
}

/// Identifiers a source text must mention for [`rewrite`] to change it or warn about it,
/// provided its own file keeps its path, module key and `#[path]` explicitness (#281).
///
/// Sound by construction: a rewritten path resolves to a moved module key whose last segment
/// the text spells (the key cannot be an ancestor of an unmoved, re-keyed-nowhere file); a
/// rewritten `mod` declaration names its moved target; `#[path]` and `include*!` targets only
/// change inside `path` attributes and `include*!` macros. Everything else is skipped without
/// a `syn` parse, which on a large workspace is most of the planner's time.
struct Prefilter {
    idents: BTreeSet<String>,
}

impl Prefilter {
    fn new(workspace: &Workspace<'_>) -> Self {
        let unraw = |name: &str| name.strip_prefix("r#").unwrap_or(name).to_string();
        let mut idents: BTreeSet<String> = ["include", "include_str", "include_bytes", "path"]
            .into_iter()
            .map(str::to_string)
            .collect();
        idents.extend(
            workspace
                .modules
                .keys()
                .filter_map(|old| old.path.last())
                .map(|name| unraw(name)),
        );
        idents.extend(
            workspace
                .renames
                .keys()
                .filter_map(|from| workspace.parents.get(from))
                .map(|decl| unraw(&decl.old_name)),
        );
        Self { idents }
    }

    /// Whether `rewrite` must parse `text` of the unmoved file `path` keyed `keys`.
    fn must_parse(
        &self,
        workspace: &Workspace<'_>,
        path: &str,
        keys: &(ModKey, ModKey),
        text: &str,
    ) -> bool {
        workspace.renames.contains_key(path)
            || keys.0 != keys.1
            || workspace.old_explicit_path.contains(path)
                != workspace.new_explicit_path.contains(path)
            || text
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .any(|word| self.idents.contains(word))
    }
}

#[cfg(test)]
thread_local! {
    /// `syn::parse_file` calls made by [`rewrite`] on this thread (tests only).
    static REWRITE_PARSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn rewrite(
    text: &str,
    workspace: &Workspace<'_>,
    path: &str,
    keys: &(ModKey, ModKey),
    plan: &mut Plan,
    symbol_id: Option<&str>,
) -> Result<Option<String>, String> {
    #[cfg(test)]
    REWRITE_PARSES.with(|parses| parses.set(parses.get() + 1));
    let Ok(syntax) = syn::parse_file(text) else {
        return Ok(None);
    };
    let mut source = Source {
        workspace,
        path,
        old: keys.0.clone(),
        new: keys.1.clone(),
        inline: Vec::new(),
        edits: Vec::new(),
        warnings: Vec::new(),
        name: None,
    };
    source.visit_file(&syntax);
    if let (Some(id), Some(name)) = (symbol_id, source.name) {
        plan.symbol_names.insert(id.to_string(), name);
    }
    plan.dynamic_string_warnings.extend(source.warnings);
    if source.edits.is_empty() {
        return Ok(None);
    }
    source.edits.sort_by_key(|e| (e.range.start, e.range.end));
    let mut next = String::new();
    let mut pos = 0;
    for edit in source.edits {
        next.push_str(
            text.get(pos..edit.range.start)
                .ok_or("overlapping Rust move edits")?,
        );
        next.push_str(&edit.text);
        pos = edit.range.end;
    }
    next.push_str(text.get(pos..).ok_or("Rust move edit outside source")?);
    Ok(Some(next))
}

pub(crate) fn plan(
    snapshot: &Snapshot,
    moves: &[MoveRequest],
    root: Option<&Path>,
) -> Result<Plan, String> {
    let containers: Vec<_> = snapshot
        .containers
        .values()
        .filter(|c| c.language == "rust")
        .collect();
    let paths = containers.iter().map(|c| c.path_meta.as_str()).collect();
    let renames = expand(&paths, moves)?;
    let by_container = snapshot.symbols_by_container();
    let mut old_explicit_path = BTreeSet::new();
    let mut parents = BTreeMap::new();
    let mut ambiguous = BTreeSet::new();
    let mut converged = false;
    for _ in 0..=128 {
        parents = BTreeMap::new();
        ambiguous = BTreeSet::new();
        let mut next_explicit = BTreeSet::new();
        for c in &containers {
            let explicit_path = old_explicit_path.contains(&c.path_meta);
            for sv in by_container
                .get(c.container_id.as_str())
                .into_iter()
                .flatten()
            {
                if sv.kind == "mod"
                    && let Ok(syntax) = syn::parse_file(&sv.body)
                {
                    ModuleDeclarations {
                        file: &c.path_meta,
                        explicit_path,
                        paths: &paths,
                        renames: &renames,
                        parents: &mut parents,
                        explicit_targets: &mut next_explicit,
                        inline: Vec::new(),
                        ambiguous: &mut ambiguous,
                    }
                    .visit_file(&syntax);
                }
            }
            // No span outlives a container: keep proc_macro2's span map from growing.
            crate::release_spans();
        }
        if next_explicit == old_explicit_path {
            converged = true;
            break;
        }
        old_explicit_path = next_explicit;
    }
    if !converged {
        return Err("Rust #[path] module declarations form a cycle or exceed 128 levels".into());
    }
    if let Some(path) = ambiguous.iter().find(|path| renames.contains_key(*path)) {
        return Err(format!(
            "Rust module `{path}` has multiple declaring modules"
        ));
    }
    let mut explicit_memo = BTreeMap::new();
    let mut new_explicit_path = BTreeSet::new();
    for path in &paths {
        if will_have_explicit_path(path, &parents, &renames, &paths, &mut explicit_memo, 0) {
            new_explicit_path.insert((*path).to_string());
        }
    }
    let mut modules = BTreeMap::new();
    let mut keys = BTreeMap::new();
    let mut logical_destinations = BTreeMap::new();
    let mut crates = BTreeSet::new();
    for path in &paths {
        let (old, new) = module_keys(path, &parents, &renames, 0)?;
        if let Some(dest) = renames.get(*path) {
            let old_file = module_key_for_path(path);
            let new_file = module_key_for_path(dest);
            if old_file.krate != new_file.krate
                && !(old_file.path.is_empty()
                    && new_file.path.is_empty()
                    && parent(path) == parent(dest))
            {
                return Err(format!(
                    "Rust move crosses crate roots: `{path}` -> `{dest}`"
                ));
            }
            if old.path.is_empty() != new.path.is_empty() {
                return Err(format!(
                    "Rust move changes a crate root into a module or vice versa: `{path}`"
                ));
            }
        }
        if old != new {
            if let Some(name) = new.path.last()
                && syn::parse_str::<syn::Ident>(name).is_err()
            {
                return Err(format!("invalid Rust module name `{name}`"));
            }
            modules.insert(old.clone(), new.clone());
        }
        if !new.path.is_empty()
            && let Some((prior_path, prior_key)) =
                logical_destinations.insert(new.clone(), (*path, old.clone()))
            && prior_key != old
        {
            return Err(format!(
                "Rust module collision after move: `{prior_path}` and `{path}`"
            ));
        }
        crates.insert(old.krate.clone());
        keys.insert(*path, (old, new));
    }
    let workspace = Workspace {
        paths,
        parents,
        old_explicit_path,
        new_explicit_path,
        renames,
        modules,
        crates: crate_names(&crates, root),
    };
    let mut plan = Plan {
        external_file_edits: manifest_edits(root, &workspace.renames),
        ..Plan::default()
    };
    let prefilter = Prefilter::new(&workspace);
    for c in containers {
        let path = c.path_meta.as_str();
        let Some(key) = keys.get(path) else { continue };
        let mut rewritten_header = Vec::with_capacity(c.external_imports.len());
        for entry in &c.external_imports {
            let rewritten = if prefilter.must_parse(&workspace, path, key, entry) {
                rewrite(entry, &workspace, path, key, &mut plan, None)?
            } else {
                None
            };
            rewritten_header.push(rewritten.unwrap_or_else(|| entry.clone()));
        }
        let external_imports = (rewritten_header != c.external_imports).then_some(rewritten_header);
        let mut symbol_rewrites = Vec::new();
        for sv in by_container
            .get(c.container_id.as_str())
            .into_iter()
            .flatten()
        {
            if !prefilter.must_parse(&workspace, path, key, &sv.body) {
                continue;
            }
            if let Some(body) = rewrite(
                &sv.body,
                &workspace,
                path,
                key,
                &mut plan,
                Some(&sv.symbol_id),
            )? {
                symbol_rewrites.push(SymbolRewrite {
                    symbol_id: sv.symbol_id.clone(),
                    body,
                });
            }
        }
        // Every span of this container's parses is gone (edits hold byte ranges only).
        crate::release_spans();
        if let Some(dest) = workspace.renames.get(path) {
            plan.container_renames.push(Rename {
                from_path: path.to_string(),
                to_path: dest.clone(),
                external_imports,
                symbol_rewrites,
            });
        } else if external_imports.is_some() || !symbol_rewrites.is_empty() {
            plan.file_rewrites.push(Rewrite {
                path: path.to_string(),
                external_imports,
                symbol_rewrites,
            });
        }
    }
    plan.container_renames
        .sort_by(|a, b| a.from_path.cmp(&b.from_path));
    plan.file_rewrites.sort_by(|a, b| a.path.cmp(&b.path));
    plan.dynamic_string_warnings
        .sort_by(|a, b| (&a.path, a.line, &a.snippet).cmp(&(&b.path, b.line, &b.snippet)));
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::{MoveRequest, plan};
    use serde_json::{Value, json};
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Fixture(PathBuf);

    impl Fixture {
        fn new(files: &[(&str, &str)]) -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let path = std::env::temp_dir().join(format!(
                "sace-rs-moves-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed),
            ));
            let fixture = Self(path);
            for (file, body) in files {
                let file = fixture.0.join(file);
                fs::create_dir_all(file.parent().unwrap()).unwrap();
                fs::write(file, body).unwrap();
            }
            fixture
        }

        fn plan(&self, from: &str, to: &str) -> Result<Value, String> {
            let snapshot = crate::import::import_repo(&self.0)?;
            let request = MoveRequest {
                from_path: from.into(),
                to_path: to.into(),
            };
            Ok(serde_json::to_value(plan(&snapshot, &[request], Some(&self.0))?).unwrap())
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn rename_file_rewrites_declaration_imports_and_callers() {
        let f = Fixture::new(&[
            (
                "Cargo.toml",
                "[package]\nname = 'move-demo'\nversion = '0.1.0'\n",
            ),
            (
                "src/lib.rs",
                "pub mod bar;\nuse crate::{bar::f, bar as retained};\npub fn g() { crate::bar::f(); bar::f(); let _ = \"crate::bar::f()\"; }\n",
            ),
            ("src/bar.rs", "pub fn f() {}\n"),
            (
                "tests/external.rs",
                "use move_demo::bar::f;\nfn test() { move_demo::bar::f(); }\n",
            ),
        ]);
        let result = f.plan("src/bar.rs", "src/baz.rs").unwrap();
        assert_eq!(result["container_renames"][0]["to_path"], "src/baz.rs");
        let lib = &result["file_rewrites"][0];
        assert_eq!(lib["path"], "src/lib.rs");
        let headers = lib["external_imports"].to_string();
        assert!(headers.contains("crate::baz::f"), "{headers}");
        assert!(headers.contains("crate::baz as retained"), "{headers}");
        let rewrites = lib["symbol_rewrites"].as_array().unwrap();
        assert!(
            rewrites.iter().any(|w| w["body"] == "pub mod baz;"),
            "{lib}"
        );
        assert!(
            rewrites.iter().any(|w| w["body"].as_str().is_some_and(|b| b
                .matches("crate::baz::f();")
                .count()
                == 2
                && b.contains("\"crate::bar::f()\""))),
            "{lib}"
        );
        assert!(
            result["file_rewrites"][1]
                .to_string()
                .contains("move_demo::baz::f")
        );
        assert_eq!(
            result["symbol_names"]
                .as_object()
                .unwrap()
                .values()
                .next()
                .unwrap(),
            "baz"
        );
    }

    /// #281: the planner only parses texts that can mention a moved module; a move in a large
    /// workspace must not `syn`-parse every unrelated symbol, yet still rewrites every caller.
    #[test]
    fn unrelated_containers_are_not_parsed() {
        use std::fmt::Write as _;
        let mut files = vec![
            (
                "Cargo.toml".to_string(),
                "[package]\nname = 'move-demo'\nversion = '0.1.0'\n".to_string(),
            ),
            (
                "src/lib.rs".to_string(),
                "pub mod bar;\npub mod user;\n".to_string(),
            ),
            ("src/bar.rs".to_string(), "pub fn f() {}\n".to_string()),
            (
                "src/user.rs".to_string(),
                "pub fn g() { crate::bar::f(); }\n".to_string(),
            ),
        ];
        let mut lib = "pub mod bar;\npub mod user;\n".to_string();
        for i in 0..40 {
            _ = writeln!(lib, "pub mod other{i};");
            files.push((
                format!("src/other{i}.rs"),
                format!("pub fn h{i}() -> u32 {{ {i} }}\npub struct S{i}(u32);\n"),
            ));
        }
        files[1].1 = lib;
        let borrowed: Vec<(&str, &str)> = files
            .iter()
            .map(|(path, body)| (path.as_str(), body.as_str()))
            .collect();
        let f = Fixture::new(&borrowed);
        super::REWRITE_PARSES.with(|parses| parses.set(0));
        let result = f.plan("src/bar.rs", "src/baz.rs").unwrap();
        let parses = super::REWRITE_PARSES.with(std::cell::Cell::get);
        assert!(
            result.to_string().contains("crate::baz::f()"),
            "the caller is still rewritten: {result}"
        );
        assert!(
            result.to_string().contains("pub mod baz;"),
            "the declaration is still rewritten: {result}"
        );
        assert!(
            parses < 10,
            "only the moved file, its declaration and its caller are parsed, not 80 unrelated \
             symbols: {parses} parses"
        );
    }

    #[test]
    fn physical_subdirectory_move_retains_the_module_attachment() {
        let f = Fixture::new(&[
            (
                "src/lib.rs",
                "pub mod bar;\npub fn helper() {}\npub fn main() { crate::bar::f(); }\n",
            ),
            (
                "src/bar.rs",
                "use super::helper;\npub fn f() { helper(); }\n",
            ),
        ]);
        let result = f.plan("src/bar.rs", "src/sub/bar.rs").unwrap();
        assert_eq!(result["container_renames"][0]["to_path"], "src/sub/bar.rs");
        let rewrites = &result["file_rewrites"][0]["symbol_rewrites"];
        assert_eq!(rewrites.as_array().unwrap().len(), 1, "{result}");
        assert_eq!(
            rewrites[0]["body"],
            "#[path = \"sub/bar.rs\"]\npub mod bar;"
        );
    }

    #[test]
    fn directory_prefix_and_relative_imports_follow_the_renamed_module() {
        let f = Fixture::new(&[
            ("src/lib.rs", "pub mod first;\n"),
            ("src/first/mod.rs", "pub mod child;\npub fn f() {}\n"),
            (
                "src/first/child.rs",
                "use super::f;\npub fn g() { crate::first::f(); }\n",
            ),
        ]);
        let result = f.plan("src/first/", "src/next/").unwrap();
        assert_eq!(result["container_renames"].as_array().unwrap().len(), 2);
        let child = &result["container_renames"][0];
        assert_eq!(child["to_path"], "src/next/child.rs");
        assert!(child.to_string().contains("crate::next::f"));
        assert_eq!(
            result["file_rewrites"][0]["symbol_rewrites"][0]["body"],
            "pub mod next;"
        );
    }

    #[test]
    fn reports_explicit_paths_and_manifest_targets() {
        let f = Fixture::new(&[
            (
                "Cargo.toml",
                "[package]\nname = 'demo'\nversion = '0.1.0'\n[[bin]]\npath = 'src/bin/old.rs' # keep\n",
            ),
            (
                "src/lib.rs",
                "#[path = \"bin/old.rs\"]\nmod old;\nconst TEXT: &str = include_str!(\"bin/old.rs\");\n",
            ),
            ("src/bin/old.rs", "fn main() {}\n"),
        ]);
        let result = f.plan("src/bin/old.rs", "src/bin/new.rs").unwrap();
        assert_eq!(
            result["external_file_edits"][0]["after"],
            "path = 'src/bin/new.rs' # keep"
        );
        assert_eq!(
            result["dynamic_string_warnings"].as_array().unwrap().len(),
            2
        );
        assert!(
            result["file_rewrites"][0]
                .to_string()
                .contains("bin/new.rs")
        );
    }

    #[test]
    fn rejects_invalid_moves() {
        let f = Fixture::new(&[
            (
                "Cargo.toml",
                "[package]\nname = 'demo'\nversion = '0.1.0'\n",
            ),
            ("src/lib.rs", "mod old;\n"),
            ("src/old.rs", "fn f() {}\n"),
        ]);
        for (from, to) in [
            ("", "src/new.rs"),
            ("missing.rs", "src/new.rs"),
            ("src/old.rs", "src/lib.rs"),
            ("src/old.rs", "src/new.txt"),
            ("src/old.rs", "../new.rs"),
            ("src/old.rs", "crates/another/src/new.rs"),
            ("Cargo.toml", "other/Cargo.toml"),
        ] {
            assert!(f.plan(from, to).is_err(), "{from} -> {to}");
        }
        assert!(plan(&crate::model::Snapshot::default(), &[], None).is_err());
    }

    #[test]
    fn move_containers_rpc_returns_the_module_rename_and_preserves_its_id() {
        let f = Fixture::new(&[
            ("src/lib.rs", "pub mod old;\n"),
            ("src/old.rs", "pub struct Example;\n"),
        ]);
        let snapshot = crate::import::import_repo(&f.0).unwrap();
        let module = snapshot
            .symbols
            .values()
            .find(|sv| sv.kind == "mod")
            .unwrap();
        let params = json!({
            "snapshot": snapshot,
            "moves": [{"from_path": "src/old.rs", "to_path": "src/new.rs"}]
        });
        let result = crate::stdio::handle(
            &crate::RustAdapter::default(),
            "plan_move_containers",
            &params,
        )
        .unwrap();
        assert_eq!(result["symbol_names"][&module.symbol_id], "new");
        assert_eq!(
            result["file_rewrites"][0]["symbol_rewrites"][0]["symbol_id"],
            module.symbol_id
        );
    }

    #[test]
    fn preserves_self_receivers_and_restricted_visibilities_in_moved_files() {
        let f = Fixture::new(&[
            ("src/lib.rs", "pub mod first;\n"),
            ("src/first.rs", "pub mod child;\n"),
            (
                "src/first/child.rs",
                concat!(
                    "pub(super) struct Boxed { val: u32 }\n",
                    "pub(self) fn helper() -> u32 { 1 }\n",
                    "pub(in crate::first) fn scoped() -> u32 { self::helper() }\n",
                    "impl Boxed {\n",
                    "    pub(super) fn read(&self) -> u32 { self.val + self.extra() }\n",
                    "    fn extra(&self) -> u32 { self.val }\n",
                    "    pub(super) fn into_self(self) -> Self { self }\n",
                    "}\n",
                ),
            ),
        ]);
        let snapshot = crate::import::import_repo(&f.0).unwrap();
        let moves = vec![
            MoveRequest {
                from_path: "src/first.rs".into(),
                to_path: "src/next.rs".into(),
            },
            MoveRequest {
                from_path: "src/first".into(),
                to_path: "src/next".into(),
            },
        ];
        let result = plan(&snapshot, &moves, Some(&f.0)).unwrap();
        let value = serde_json::to_value(&result).unwrap();
        let child_rewrites: Vec<String> = value["container_renames"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| r["to_path"] == "src/next/child.rs")
            .flat_map(|r| r["symbol_rewrites"].as_array().unwrap().iter())
            .map(|sr| sr["body"].as_str().unwrap().to_string())
            .collect();
        let joined = child_rewrites.join("\n");
        // Every rewritten symbol must stay valid Rust syntax: no `crate::...` replacing `self`,
        // no `pub(crate::...)` missing `in`.
        for body in &child_rewrites {
            assert!(
                syn::parse_file(body).is_ok(),
                "rewritten body is invalid Rust:\n{body}"
            );
        }
        assert!(
            !joined.contains("pub(crate::"),
            "bare pub(super)/pub(self) must never become invalid pub(crate::...):\n{joined}"
        );
        assert!(
            !joined.contains("crate::next::child.val")
                && !joined.contains("crate::next::child.extra")
                && !joined.contains("{ crate::next::child }"),
            "bare `self` receiver must never be rewritten:\n{joined}"
        );
        assert!(
            joined.contains("pub(in crate::next) fn scoped"),
            "explicit `pub(in crate::first)` must rewrite to `pub(in crate::next)`:\n{joined}"
        );
    }

    #[test]
    fn explicit_path_parent_uses_parent_dir_for_child_mod_declarations() {
        let f = Fixture::new(&[
            ("src/lib.rs", "pub mod foo;\n"),
            ("src/foo.rs", "pub mod child;\n"),
            ("src/foo/child.rs", "pub fn val() -> u32 { 7 }\n"),
        ]);
        let snapshot = crate::import::import_repo(&f.0).unwrap();
        let moves = vec![
            MoveRequest {
                from_path: "src/foo.rs".into(),
                to_path: "src/sub/foo.rs".into(),
            },
            MoveRequest {
                from_path: "src/foo/child.rs".into(),
                to_path: "src/sub/foo/child.rs".into(),
            },
        ];
        let result = plan(&snapshot, &moves, Some(&f.0)).unwrap();
        let value = serde_json::to_value(&result).unwrap();
        let lib_rewrite = value["file_rewrites"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["path"] == "src/lib.rs")
            .expect("src/lib.rs rewritten");
        assert!(
            lib_rewrite
                .to_string()
                .contains("#[path = \\\"sub/foo.rs\\\"]"),
            "src/lib.rs should attach #[path = \"sub/foo.rs\"]: {lib_rewrite}"
        );
        let foo_rename = value["container_renames"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["to_path"] == "src/sub/foo.rs")
            .expect("src/sub/foo.rs must rewrite pub mod child with #[path]");
        assert!(
            foo_rename
                .to_string()
                .contains("#[path = \\\"foo/child.rs\\\"]"),
            "src/sub/foo.rs loaded via #[path] resolves child mods relative to src/sub/: {foo_rename}"
        );
    }

    #[test]
    fn cyclic_explicit_path_declarations_fail_closed_instead_of_hanging() {
        let f = Fixture::new(&[
            ("src/a.rs", "mod inner { #[path = \"b.rs\"] mod b; }\n"),
            (
                "src/a/inner/b.rs",
                "mod inner { #[path = \"../../../../a.rs\"] mod a; }\n",
            ),
        ]);
        let snapshot = crate::import::import_repo(&f.0).unwrap();
        let moves = vec![MoveRequest {
            from_path: "src/a.rs".into(),
            to_path: "src/c.rs".into(),
        }];
        let Err(err) = plan(&snapshot, &moves, Some(&f.0)) else {
            panic!("expected cyclic #[path] declarations to fail closed");
        };
        assert!(
            err.contains("cycle or exceed 128 levels"),
            "expected bounded cycle error, got: {err}"
        );
    }
}
