//! Intra-crate name resolution over a snapshot: module tree (from file paths and `mod` items),
//! `use` imports (incl. re-exports and globs), and `refs` / `dep_order` extraction.
//!
//! Resolution is deliberately syntactic and over-approximating: an extra edge only widens
//! `impacted`, and real soundness comes from `cargo check` over the whole crate in
//! `validate_scoped`.

use crate::extract::{parse_single_item, type_name};
use crate::model::SnapshotExt as _;
use crate::model::{DepOrderEntry, DependencyEdge, EdgeKind, Snapshot, SymbolVersion};
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use syn::visit::{self, Visit};
use syn::{Item, UseTree};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct ModKey {
    pub krate: String,
    pub path: Vec<String>,
}

impl ModKey {
    fn root(&self) -> ModKey {
        ModKey {
            krate: self.krate.clone(),
            path: Vec::new(),
        }
    }
    fn parent(&self) -> Option<ModKey> {
        if self.path.is_empty() {
            return None;
        }
        let mut p = self.path.clone();
        p.pop();
        Some(ModKey {
            krate: self.krate.clone(),
            path: p,
        })
    }
    fn child(&self, name: &str) -> ModKey {
        let mut p = self.path.clone();
        p.push(name.to_string());
        ModKey {
            krate: self.krate.clone(),
            path: p,
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) struct ItemRef {
    pub sym: String,
    pub kind: String,
    pub namespace: String,
}

#[derive(Debug, Clone)]
enum Res {
    Mod(ModKey),
    Item(ItemRef),
}

#[derive(Debug, Default)]
struct ModInfo {
    ctr: Option<String>,
    items: BTreeMap<String, Vec<ItemRef>>,
    child_mods: BTreeMap<String, ModKey>,
    /// Child module containers in declaration order (for `dep_order`).
    child_order: Vec<String>,
    uses: BTreeMap<String, Vec<String>>,
    use_order: Vec<Vec<String>>,
    globs: Vec<Vec<String>>,
    /// `globs` resolved to their target modules ONCE in `CrateIndex::build` (declaration order,
    /// deduplicated, never the module itself).
    glob_mods: Vec<ModKey>,
}

/// Namespace preference order of one lookup; the first entry identifies it in the memo.
type Pref = &'static [&'static str];

const TYPE_FIRST: Pref = &["type", "value", "macro"];
const VALUE_FIRST: Pref = &["value", "type", "macro"];
const MACRO_FIRST: Pref = &["macro", "value", "type"];

/// Bound on the glob-target fixed point in `CrateIndex::build`. A glob path normally resolves
/// without other globs (`super::*`, `crate::a::*`), so this converges in 1–2 rounds.
const GLOB_FIXPOINT_ROUNDS: usize = 8;

/// Cycle guard of one top-level resolution: the explicit `use` re-exports currently being
/// followed. Re-entering one is a cycle (`a::X` -> `b::X` -> `a::X`), which is cut (as `None`),
/// and every lookup whose answer depended on a cut is kept out of the memo.
#[derive(Default)]
struct Guard {
    active: BTreeSet<(ModKey, String)>,
    cut: bool,
}

/// One module's own answer to a name lookup, before its glob imports are consulted.
enum Local {
    Found(Res),
    /// An explicit `use` for the name exists but does not resolve: globs are not consulted.
    Stop,
    Continue,
}

fn is_type_kind(kind: &str) -> bool {
    matches!(
        kind,
        "struct" | "enum" | "union" | "trait" | "trait_alias" | "type_alias"
    )
}

pub(crate) fn base_name(display: &str) -> &str {
    display
        .rsplit_once('#')
        .filter(|(_, suffix)| !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit()))
        .map_or(display, |(name, _)| name)
}

/// Module key of a `.rs` file from its repo-relative path. `tests/`, `examples/` and `benches/`
/// targets are recognised at any depth (`crates/x/tests/api.rs`), not only at the repo root.
pub(crate) fn module_key_for_path(path_meta: &str) -> ModKey {
    let comps: Vec<&str> = path_meta.split('/').collect();
    let (krate, rest): (String, Vec<&str>) =
        if let Some(i) = comps.iter().rposition(|c| *c == "src") {
            let rest = comps[i + 1..].to_vec();
            if rest.first() == Some(&"bin") && rest.len() >= 2 {
                if rest.len() == 2 {
                    return ModKey {
                        krate: path_meta.to_string(),
                        path: Vec::new(),
                    };
                }
                (comps[..i + 3].join("/"), comps[i + 3..].to_vec())
            } else {
                (comps[..=i].join("/"), rest)
            }
        } else if let Some(i) = comps
            .iter()
            .rposition(|c| matches!(*c, "tests" | "examples" | "benches"))
            .filter(|i| i + 1 < comps.len())
        {
            // `<pkg>/tests/api.rs` is its own crate; `<pkg>/tests/it/main.rs` roots crate
            // `<pkg>/tests/it`, whose `mod`s live next to it.
            if i + 2 == comps.len() {
                return ModKey {
                    krate: path_meta.to_string(),
                    path: Vec::new(),
                };
            }
            (comps[..i + 2].join("/"), comps[i + 2..].to_vec())
        } else {
            (String::new(), comps)
        };
    let mut path: Vec<String> = rest.iter().map(ToString::to_string).collect();
    if let Some(last) = path.pop() {
        let is_root = path.is_empty() && (last == "lib.rs" || last == "main.rs");
        if !is_root && last != "mod.rs" {
            path.push(last.trim_end_matches(".rs").to_string());
        }
    }
    ModKey { krate, path }
}

/// Flatten a `use` tree into `(alias, path)` pairs and glob prefixes.
pub(crate) fn flatten_use(
    tree: &UseTree,
    prefix: &mut Vec<String>,
    out: &mut Vec<(String, Vec<String>)>,
    globs: &mut Vec<Vec<String>>,
) {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            flatten_use(&p.tree, prefix, out, globs);
            prefix.pop();
        }
        UseTree::Name(n) => {
            let name = n.ident.to_string();
            if name == "self" {
                if let Some(last) = prefix.last() {
                    out.push((last.clone(), prefix.clone()));
                }
            } else {
                let mut p = prefix.clone();
                p.push(name.clone());
                out.push((name, p));
            }
        }
        UseTree::Rename(r) => {
            let name = r.ident.to_string();
            let mut p = prefix.clone();
            if name != "self" {
                p.push(name);
            }
            out.push((r.rename.to_string(), p));
        }
        UseTree::Glob(_) => globs.push(prefix.clone()),
        UseTree::Group(g) => {
            for t in &g.items {
                flatten_use(t, prefix, out, globs);
            }
        }
    }
}

type MemoKey = (ModKey, String, &'static str);

/// Cargo packages with Rust source in the import, keyed by their manifest directory.
struct WorkspaceCrates {
    root: std::path::PathBuf,
    packages: BTreeMap<std::path::PathBuf, serde_json::Value>,
    libraries: BTreeMap<std::path::PathBuf, (String, String)>,
}

impl WorkspaceCrates {
    fn load(snap: &Snapshot, root: &Path, state: &mut crate::check::MetaCache) -> Option<Self> {
        let root = root.canonicalize().ok()?;
        let parents: BTreeSet<_> = snap
            .containers
            .values()
            .filter(|c| c.language == "rust")
            .filter_map(|c| Path::new(&c.path_meta).parent())
            .collect();
        let mut manifests: BTreeSet<_> = parents
            .iter()
            .filter_map(|parent| {
                parent
                    .ancestors()
                    .map(|dir| root.join(dir))
                    .find(|dir| dir.join("Cargo.toml").is_file())
            })
            .collect();
        // A single package already resolves its own library without invoking Cargo.
        if manifests.len() < 2 {
            return None;
        }
        if root.join("Cargo.toml").is_file() {
            manifests.insert(root.clone());
        }
        let mut packages = BTreeMap::new();
        for dir in manifests {
            if packages.contains_key(&dir) {
                continue;
            }
            let Ok(metadata) = crate::check::metadata(state, &dir) else {
                continue;
            };
            for package in metadata["packages"].as_array().into_iter().flatten() {
                if let Some(dir) = package["manifest_path"]
                    .as_str()
                    .and_then(|path| Path::new(path).parent())
                {
                    packages
                        .entry(dir.to_path_buf())
                        .or_insert_with(|| package.clone());
                }
            }
        }
        let libraries = packages
            .iter()
            .filter_map(|(dir, package)| {
                let target = package["targets"].as_array()?.iter().find(|target| {
                    target["kind"].as_array().is_some_and(|kinds| {
                        kinds
                            .iter()
                            .filter_map(serde_json::Value::as_str)
                            .any(|kind| matches!(kind, "lib" | "rlib" | "dylib" | "proc-macro"))
                    })
                })?;
                let name = target["name"].as_str()?.replace('-', "_");
                let source = Path::new(target["src_path"].as_str()?)
                    .strip_prefix(&root)
                    .ok()?
                    .to_str()?
                    .replace('\\', "/");
                Some((dir.clone(), (name, source)))
            })
            .collect();
        Some(Self {
            root,
            packages,
            libraries,
        })
    }

    fn package(&self, path: &str) -> Option<(&std::path::PathBuf, &serde_json::Value)> {
        self.root
            .join(path)
            .ancestors()
            .skip(1)
            .find_map(|dir| self.packages.get_key_value(dir))
    }

    fn module_key(&self, path: &str) -> ModKey {
        let fallback = module_key_for_path(path);
        let Some((_, source)) = self
            .package(path)
            .and_then(|(dir, _)| self.libraries.get(dir))
        else {
            return fallback;
        };
        let Some(directory) = Path::new(source).parent().and_then(Path::to_str) else {
            return fallback;
        };
        if path == source {
            return ModKey {
                krate: directory.to_string(),
                path: Vec::new(),
            };
        }
        if fallback.krate == directory || aux_package(&fallback.krate).is_some() {
            return fallback;
        }
        // Cargo allows library roots outside `src/`. Their out-of-line modules still live
        // alongside the root file and follow the usual `mod.rs` / `name.rs` conventions.
        let Ok(relative) = Path::new(path).strip_prefix(directory) else {
            return fallback;
        };
        if relative == Path::new("build.rs") {
            return fallback;
        }
        let mut key = module_key_for_path(&format!("src/{}", relative.display()));
        key.krate = directory.to_string();
        key
    }

    fn library_keys(
        &self,
        path_to_ctr: &BTreeMap<&str, &str>,
        ctr_mod: &BTreeMap<String, ModKey>,
    ) -> BTreeMap<std::path::PathBuf, (String, ModKey)> {
        self.libraries
            .iter()
            .filter_map(|(dir, (name, path))| {
                let key = ctr_mod.get(*path_to_ctr.get(path.as_str())?)?;
                Some((dir.clone(), (name.clone(), key.clone())))
            })
            .collect()
    }

    fn add_externs(
        &self,
        snap: &Snapshot,
        ctr_mod: &BTreeMap<String, ModKey>,
        libraries: &BTreeMap<std::path::PathBuf, (String, ModKey)>,
        externs: &mut BTreeMap<String, BTreeMap<String, ModKey>>,
    ) {
        let mut seen = BTreeSet::new();
        for (cid, from) in ctr_mod {
            let Some(container) = snap.containers.get(cid) else {
                continue;
            };
            let path = &container.path_meta;
            if Path::new(path)
                .file_name()
                .is_some_and(|name| name == "build.rs")
            {
                continue;
            }
            let Some((dir, package)) = self.package(path) else {
                continue;
            };
            if !seen.insert((&from.krate, dir)) {
                continue;
            }
            let names = externs.entry(from.krate.clone()).or_default();
            for dep in package["dependencies"].as_array().into_iter().flatten() {
                if dep["kind"] == "build" {
                    continue;
                }
                let Some((name, library)) = dep["path"]
                    .as_str()
                    .and_then(|path| libraries.get(Path::new(path)))
                else {
                    continue;
                };
                let alias = dep["rename"].as_str().unwrap_or(name).replace('-', "_");
                names.insert(alias, library.clone());
            }
            if let Some((name, library)) = libraries.get(dir)
                && from.krate != library.krate
            {
                names.insert(name.clone(), library.clone());
            }
        }
    }
}

/// A leading `::` starts in the extern prelude, bypassing local names.
fn absolute_prefix(absolute: bool) -> Vec<String> {
    if absolute {
        vec![String::new()]
    } else {
        Vec::new()
    }
}

pub(crate) struct CrateIndex {
    mods: BTreeMap<ModKey, ModInfo>,
    ctr_mod: BTreeMap<String, ModKey>,
    impls_of: BTreeMap<String, BTreeSet<String>>,
    impl_owners: BTreeMap<String, String>,
    impl_members: BTreeMap<String, BTreeMap<String, Vec<ItemRef>>>,
    trait_impls: BTreeSet<String>,
    legacy_impls: BTreeSet<String>,
    /// Crate key -> extern crate name -> the library's root module.
    ext: BTreeMap<String, BTreeMap<String, ModKey>>,
    /// `(module, name, preference)` -> lookup result, for every lookup that hit no cycle cut.
    /// Repeated lookups of the same name (`String`, `Option`, a missing std name, ...) from the
    /// same module are answered once per index.
    memo: RefCell<BTreeMap<MemoKey, Option<Res>>>,
    /// Module visits by uncached lookups (tests assert the resolver's work is bounded).
    #[cfg(test)]
    probes: std::cell::Cell<usize>,
}

impl CrateIndex {
    /// `O(S log S)` in the number of symbols plus one memoized lookup per distinct
    /// `(module, name)`: symbols are grouped by container once, glob targets are resolved once
    /// per module, and no lookup visits a module twice.
    #[cfg(test)]
    pub(crate) fn build(snap: &Snapshot) -> Self {
        Self::build_in(snap, None)
    }

    /// Build the name index for an import, including workspace dependencies when present.
    #[cfg(test)]
    pub(crate) fn build_in(snap: &Snapshot, root: Option<&Path>) -> Self {
        Self::build_cached(snap, root, &mut crate::check::MetaCache::default())
    }

    /// Reuse the adapter's Cargo metadata cache when re-analyzing edited symbols.
    pub(crate) fn build_cached(
        snap: &Snapshot,
        root: Option<&Path>,
        state: &mut crate::check::MetaCache,
    ) -> Self {
        let workspace = root.and_then(|root| WorkspaceCrates::load(snap, root, state));
        let mut idx = CrateIndex {
            mods: BTreeMap::new(),
            ctr_mod: BTreeMap::new(),
            impls_of: BTreeMap::new(),
            impl_owners: BTreeMap::new(),
            impl_members: BTreeMap::new(),
            trait_impls: BTreeSet::new(),
            legacy_impls: BTreeSet::new(),
            ext: BTreeMap::new(),
            memo: RefCell::new(BTreeMap::new()),
            #[cfg(test)]
            probes: std::cell::Cell::new(0),
        };
        let by_ctr = snap.symbols_by_container();
        let ctr_syms = |cid: &str| by_ctr.get(cid).map(Vec::as_slice).unwrap_or_default();
        let path_to_ctr: BTreeMap<&str, &str> = snap
            .containers
            .values()
            .filter(|c| c.language == "rust")
            .map(|c| (c.path_meta.as_str(), c.container_id.as_str()))
            .collect();

        // Pass 1: default module keys from file paths, plus `#[path = ".."]` overrides.
        for c in snap.containers.values().filter(|c| c.language == "rust") {
            let key = workspace.as_ref().map_or_else(
                || module_key_for_path(&c.path_meta),
                |workspace| workspace.module_key(&c.path_meta),
            );
            idx.ctr_mod.insert(c.container_id.clone(), key);
        }
        let libraries = workspace
            .as_ref()
            .map(|workspace| workspace.library_keys(&path_to_ctr, &idx.ctr_mod))
            .unwrap_or_default();
        for c in snap.containers.values().filter(|c| c.language == "rust") {
            let parent = idx.ctr_mod[&c.container_id].clone();
            for sv in ctr_syms(&c.container_id) {
                // Only a `#[path]` attribute on an out-of-line module re-keys it: rule out the
                // common inline modules (whole test modules) without a full parse.
                if sv.kind != "mod" || !sv.body.contains("path") || is_inline_mod(&sv.body) {
                    continue;
                }
                let Ok(Item::Mod(m)) = parse_single_item(&sv.body) else {
                    continue;
                };
                if m.content.is_some() {
                    continue;
                }
                if let Some(p) = path_attr(&m.attrs) {
                    let dir = c.path_meta.rsplit_once('/').map_or("", |(d, _)| d);
                    let target = normalize_rel(&if dir.is_empty() {
                        p
                    } else {
                        format!("{dir}/{p}")
                    });
                    if let Some(cid) = path_to_ctr.get(target.as_str()) {
                        idx.ctr_mod
                            .insert(cid.to_string(), parent.child(&m.ident.to_string()));
                    }
                }
            }
        }
        // A package with both `src/lib.rs` and `src/main.rs` builds two crates: the binary root
        // gets its own key and reaches the library by crate name (below).
        for c in snap.containers.values().filter(|c| c.language == "rust") {
            if let Some(pkg) = c.path_meta.strip_suffix("src/main.rs")
                && (pkg.is_empty() || pkg.ends_with('/'))
                && (path_to_ctr.contains_key(format!("{pkg}src/lib.rs").as_str())
                    || libraries
                        .values()
                        .any(|(_, library)| idx.ctr_mod.get(&c.container_id) == Some(library)))
            {
                idx.ctr_mod.insert(
                    c.container_id.clone(),
                    ModKey {
                        krate: c.path_meta.clone(),
                        path: Vec::new(),
                    },
                );
            }
        }
        for (cid, key) in &idx.ctr_mod {
            idx.mods.entry(key.clone()).or_default().ctr = Some(cid.clone());
        }
        // Test / example / bench / binary crates see their package's library under its crate
        // name (`use my_crate::f;`, `my_crate::f()`).
        let krates: BTreeSet<String> = idx.ctr_mod.values().map(|k| k.krate.clone()).collect();
        let mut names: BTreeMap<String, Option<String>> = BTreeMap::new();
        for krate in krates {
            let Some(pkg) = aux_package(&krate) else {
                continue;
            };
            let lib = ModKey {
                krate: if pkg.is_empty() {
                    "src".to_string()
                } else {
                    format!("{pkg}/src")
                },
                path: Vec::new(),
            };
            let lib_file = format!("{}/lib.rs", lib.krate);
            if !path_to_ctr.contains_key(lib_file.as_str()) {
                continue;
            }
            let name = names
                .entry(pkg.clone())
                .or_insert_with(|| lib_crate_name(&pkg, root))
                .clone();
            if let Some(name) = name {
                idx.ext.entry(krate).or_default().insert(name, lib);
            }
        }
        if let Some(workspace) = &workspace {
            workspace.add_externs(snap, &idx.ctr_mod, &libraries, &mut idx.ext);
        }

        // Pass 2: items, child modules and `use` imports.
        for c in snap.containers.values().filter(|c| c.language == "rust") {
            let key = idx.ctr_mod[&c.container_id].clone();
            let mut child_order = Vec::new();
            let mut children = BTreeMap::new();
            let mut items: BTreeMap<String, Vec<ItemRef>> = BTreeMap::new();
            for sv in ctr_syms(&c.container_id) {
                let item = ItemRef {
                    sym: sv.symbol_id.clone(),
                    kind: sv.kind.clone(),
                    namespace: sv.namespace.clone(),
                };
                let name = base_name(&sv.display_name).to_string();
                if let Some(parent) = &sv.parent_id {
                    idx.impl_members
                        .entry(parent.clone())
                        .or_default()
                        .entry(name)
                        .or_default()
                        .push(item);
                    continue;
                }
                items.entry(name).or_default().push(item);
                if sv.kind == "mod" {
                    let name = base_name(&sv.display_name).to_string();
                    let child = key.child(&name);
                    if let Some(cc) = idx.mods.get(&child).and_then(|m| m.ctr.clone()) {
                        child_order.push(cc);
                    }
                    children.insert(name, child);
                }
            }
            let mut uses = BTreeMap::new();
            let mut use_order = Vec::new();
            let mut globs = Vec::new();
            for imp in &c.external_imports {
                let Ok(file) = syn::parse_file(imp) else {
                    continue;
                };
                for it in &file.items {
                    let mut pairs = Vec::new();
                    match it {
                        Item::Use(u) => {
                            let mut prefix = absolute_prefix(u.leading_colon.is_some());
                            flatten_use(&u.tree, &mut prefix, &mut pairs, &mut globs);
                        }
                        Item::ExternCrate(ext) => {
                            let name = ext.ident.to_string();
                            let alias = ext
                                .rename
                                .as_ref()
                                .map_or_else(|| name.clone(), |(_, alias)| alias.to_string());
                            let path = if name == "self" {
                                vec!["crate".to_string()]
                            } else {
                                vec![String::new(), name]
                            };
                            pairs.push((alias, path));
                        }
                        _ => continue,
                    }
                    for (alias, path) in pairs {
                        if alias != "_" {
                            uses.insert(alias, path.clone());
                        }
                        use_order.push(path);
                    }
                }
            }
            for g in &globs {
                use_order.push(g.clone());
            }
            let info = idx.mods.entry(key).or_default();
            info.items = items;
            info.child_mods = children;
            info.child_order = child_order;
            info.uses = uses;
            info.use_order = use_order;
            info.globs = globs;
        }
        idx.resolve_glob_targets();

        // Pass 3: impl blocks indexed by their self type (for `Type::assoc` edges).
        for c in snap.containers.values().filter(|c| c.language == "rust") {
            let key = idx.ctr_mod[&c.container_id].clone();
            for sv in ctr_syms(&c.container_id) {
                if sv.kind != "impl" {
                    continue;
                }
                let Ok(Item::Impl(i)) = parse_single_item(&sv.body) else {
                    continue;
                };
                if i.trait_.is_some() {
                    idx.trait_impls.insert(sv.symbol_id.clone());
                }
                if !i.items.is_empty() && !idx.impl_members.contains_key(&sv.symbol_id) {
                    idx.legacy_impls.insert(sv.symbol_id.clone());
                }
                if let syn::Type::Path(tp) = &*i.self_ty
                    && tp.qself.is_none()
                {
                    let mut segs = absolute_prefix(tp.path.leading_colon.is_some());
                    segs.extend(tp.path.segments.iter().map(|s| s.ident.to_string()));
                    if let Some((Res::Item(it), n)) =
                        idx.resolve(&key, &segs, TYPE_FIRST, &mut Guard::default())
                        && n == segs.len()
                    {
                        idx.impl_owners.insert(sv.symbol_id.clone(), it.sym.clone());
                        idx.impls_of
                            .entry(it.sym)
                            .or_default()
                            .insert(sv.symbol_id.clone());
                    }
                }
            }
        }
        idx
    }

    /// Resolve every module's glob paths to target modules, iterating to a fixed point because a
    /// glob path may itself be reached through another glob (each round sees the previous one).
    fn resolve_glob_targets(&mut self) {
        let keys: Vec<ModKey> = self.mods.keys().cloned().collect();
        for _ in 0..GLOB_FIXPOINT_ROUNDS {
            self.memo.borrow_mut().clear();
            let round: Vec<Vec<ModKey>> = keys
                .iter()
                .map(|k| {
                    let mut targets: Vec<ModKey> = Vec::new();
                    for g in &self.mods[k].globs {
                        if let Some((Res::Mod(gm), n)) =
                            self.resolve(k, g, TYPE_FIRST, &mut Guard::default())
                            && n == g.len()
                            && gm != *k
                            && !targets.contains(&gm)
                        {
                            targets.push(gm);
                        }
                    }
                    targets
                })
                .collect();
            let mut changed = false;
            for (k, targets) in keys.iter().zip(round) {
                if let Some(info) = self.mods.get_mut(k)
                    && info.glob_mods != targets
                {
                    info.glob_mods = targets;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        self.memo.borrow_mut().clear();
    }

    /// Look `name` up in module `m`: its items, child modules and explicit `use`s, then (in
    /// declaration order, depth first) the modules its globs import. Each module is visited at
    /// most once, so glob cycles (`a::*` <-> `b::*`) and dense glob meshes stay `O(modules)`.
    fn lookup_in(&self, m: &ModKey, name: &str, pref: Pref, g: &mut Guard) -> Option<Res> {
        let key: MemoKey = (m.clone(), name.to_string(), pref[0]);
        if let Some(r) = self.memo.borrow().get(&key) {
            return r.clone();
        }
        let outer_cut = std::mem::replace(&mut g.cut, false);
        let r = self.lookup_uncached(m, name, pref, g);
        if !g.cut {
            self.memo.borrow_mut().insert(key, r.clone());
        }
        g.cut |= outer_cut;
        r
    }

    fn lookup_uncached(&self, m: &ModKey, name: &str, pref: Pref, g: &mut Guard) -> Option<Res> {
        let mut seen: BTreeSet<&ModKey> = BTreeSet::new();
        let mut stack: Vec<&ModKey> = vec![m];
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            let Some(info) = self.mods.get(cur) else {
                continue;
            };
            #[cfg(test)]
            self.probes.set(self.probes.get() + 1);
            match self.lookup_local(cur, info, name, pref, g) {
                Local::Found(r) => return Some(r),
                Local::Stop => {}
                Local::Continue => {
                    stack.extend(info.glob_mods.iter().rev().filter(|gm| !seen.contains(gm)));
                }
            }
        }
        None
    }

    fn lookup_local(
        &self,
        m: &ModKey,
        info: &ModInfo,
        name: &str,
        pref: Pref,
        g: &mut Guard,
    ) -> Local {
        if let Some(cands) = info.items.get(name) {
            for ns in pref {
                if let Some(it) = cands.iter().find(|c| c.namespace == *ns && c.kind != "mod") {
                    return Local::Found(Res::Item(it.clone()));
                }
            }
            if let Some(it) = cands.iter().find(|c| c.kind != "mod") {
                return Local::Found(Res::Item(it.clone()));
            }
        }
        if let Some(k) = info.child_mods.get(name) {
            return Local::Found(Res::Mod(k.clone()));
        }
        if let Some(p) = info.uses.get(name) {
            let active = (m.clone(), name.to_string());
            if !g.active.insert(active.clone()) {
                g.cut = true;
                return Local::Stop;
            }
            let r = self.resolve(m, p, pref, g);
            g.active.remove(&active);
            return match r {
                Some((r, n)) if n == p.len() => Local::Found(r),
                _ => Local::Stop,
            };
        }
        Local::Continue
    }

    /// Resolve `segs` from module `from`. Returns the resolution and how many segments it
    /// consumed (fewer than `segs.len()` when the path continues into an item, e.g. `Type::new`).
    fn resolve(
        &self,
        from: &ModKey,
        segs: &[String],
        pref: Pref,
        g: &mut Guard,
    ) -> Option<(Res, usize)> {
        let first = segs.first()?.as_str();
        let step_pref = |i: usize| {
            if i + 1 == segs.len() {
                pref
            } else {
                TYPE_FIRST
            }
        };
        let extern_root = |name: &str| {
            self.ext
                .get(&from.krate)
                .and_then(|names| names.get(name))
                .cloned()
                .map(Res::Mod)
        };
        let (mut cur, mut i) = match first {
            "" => (extern_root(segs.get(1)?)?, 2),
            "crate" => (Res::Mod(from.root()), 1),
            "self" => (Res::Mod(from.clone()), 1),
            "super" => (Res::Mod(from.parent()?), 1),
            "Self" => return None,
            name => (
                self.lookup_in(from, name, step_pref(0), g)
                    .or_else(|| extern_root(name))?,
                1,
            ),
        };
        while i < segs.len() {
            let Res::Mod(m) = &cur else { break };
            let next = match segs[i].as_str() {
                "super" => Res::Mod(m.parent()?),
                "self" => Res::Mod(m.clone()),
                name => self.lookup_in(m, name, step_pref(i), g)?,
            };
            cur = next;
            i += 1;
        }
        Some((cur, i))
    }

    /// Top-level resolution with a fresh cycle guard.
    fn resolve_path(&self, from: &ModKey, segs: &[String], pref: Pref) -> Option<(Res, usize)> {
        self.resolve(from, segs, pref, &mut Guard::default())
    }

    fn ctr_of_sym<'a>(snap: &'a Snapshot, sym: &str) -> Option<&'a str> {
        snap.symbols.get(sym).map(|s| s.container_id.as_str())
    }

    /// Ordered dependency containers: parent module, declared child modules (both
    /// `side_effect_only`, so any closure slice pulls in the whole crate for `cargo check`), then
    /// containers of resolved `use` targets.
    pub(crate) fn dep_order(&self, snap: &Snapshot, container_id: &str) -> Vec<DepOrderEntry> {
        let mut out: Vec<DepOrderEntry> = Vec::new();
        let mut seen: BTreeSet<String> = BTreeSet::new();
        seen.insert(container_id.to_string());
        let mut push = |cid: &str, side: bool, out: &mut Vec<DepOrderEntry>| {
            if seen.insert(cid.to_string()) {
                out.push(DepOrderEntry {
                    container_id: cid.to_string(),
                    side_effect_only: side,
                });
            }
        };
        let Some(key) = self.ctr_mod.get(container_id) else {
            return out;
        };
        let mut anc = key.parent();
        while let Some(p) = anc {
            if let Some(c) = self.mods.get(&p).and_then(|m| m.ctr.as_deref()) {
                push(c, true, &mut out);
                break;
            }
            anc = p.parent();
        }
        let Some(info) = self.mods.get(key) else {
            return out;
        };
        for c in &info.child_order {
            push(c, true, &mut out);
        }
        for p in &info.use_order {
            match self.resolve_path(key, p, TYPE_FIRST) {
                Some((Res::Mod(m), _)) => {
                    if let Some(c) = self.mods.get(&m).and_then(|mi| mi.ctr.clone()) {
                        push(&c, false, &mut out);
                    }
                }
                Some((Res::Item(it), _)) => {
                    if let Some(c) = Self::ctr_of_sym(snap, &it.sym) {
                        let c = c.to_string();
                        push(&c, false, &mut out);
                    }
                }
                None => {}
            }
        }
        // Stdio analysis starts with the current container's closure. Pull in declared
        // workspace dependencies even before any symbol in this crate references them.
        if key.path.is_empty()
            && let Some(externs) = self.ext.get(&key.krate)
        {
            for library in externs.values() {
                if let Some(cid) = self.mods.get(library).and_then(|info| info.ctr.as_deref()) {
                    push(cid, true, &mut out);
                }
            }
        }
        out
    }

    fn members_named(&self, parent: &str, name: &str, ctx: Ctx) -> impl Iterator<Item = &ItemRef> {
        self.impl_members
            .get(parent)
            .and_then(|items| items.get(name))
            .into_iter()
            .flatten()
            .filter(move |item| match ctx {
                Ctx::Call => item.kind == "function",
                Ctx::Type => item.namespace == "type",
                Ctx::Value => item.namespace == "value",
                Ctx::Implements | Ctx::Macro => false,
            })
    }

    /// Resolved outgoing edges of one symbol body.
    pub(crate) fn refs_for(&self, sv: &SymbolVersion) -> (Vec<DependencyEdge>, BTreeSet<String>) {
        let Some(key) = self.ctr_mod.get(&sv.container_id) else {
            return (Vec::new(), BTreeSet::new());
        };
        let impl_id = sv
            .parent_id
            .as_deref()
            .or_else(|| (sv.kind == "impl").then_some(sv.symbol_id.as_str()));
        let mut v = RefVisitor {
            idx: self,
            module: key.clone(),
            self_sym: sv.symbol_id.clone(),
            impl_id,
            receiver_bindings: ReceiverBindings::default(),
            local_uses: BTreeMap::new(),
            local_globs: Vec::new(),
            edges: BTreeSet::new(),
            unresolved: BTreeSet::new(),
        };
        if sv.parent_id.is_some() {
            if let Ok(item) = syn::parse_str::<syn::ImplItem>(&sv.body) {
                v.visit_impl_item(&item);
            }
        } else if let Ok(item) = parse_single_item(&sv.body) {
            if let Item::Impl(i) = &item
                && let Some((path, _)) = &i.trait_
            {
                v.record_path(path, Ctx::Implements);
            }
            v.visit_item(&item);
        }
        (v.edges.into_iter().collect(), v.unresolved)
    }
}

/// Whether the `mod` item `body` lexes as an inline module (`mod name { .. }`): its `mod name`
/// is followed by a brace group. Lexing is far cheaper than parsing a whole test module; a body
/// that does not lex answers `false` (the caller then parses it as before).
fn is_inline_mod(body: &str) -> bool {
    let Ok(tokens) = body.parse::<TokenStream>() else {
        return false;
    };
    let mut after_mod = 0usize;
    for token in tokens {
        match (&token, after_mod) {
            (TokenTree::Ident(ident), 0) if ident == "mod" => after_mod = 1,
            (TokenTree::Ident(_), 1) => after_mod = 2,
            (TokenTree::Group(group), 2) => return group.delimiter() == Delimiter::Brace,
            (_, 0) => {}
            _ => return false,
        }
    }
    false
}

pub(crate) fn path_attr(attrs: &[syn::Attribute]) -> Option<String> {
    attrs.iter().find_map(|a| {
        if !a.path().is_ident("path") {
            return None;
        }
        if let syn::Meta::NameValue(nv) = &a.meta
            && let syn::Expr::Lit(l) = &nv.value
            && let syn::Lit::Str(s) = &l.lit
        {
            return Some(s.value());
        }
        None
    })
}

pub(crate) fn normalize_rel(p: &str) -> String {
    let mut out: Vec<&str> = Vec::new();
    for c in p.split('/') {
        match c {
            "" | "." => {}
            ".." => {
                out.pop();
            }
            c => out.push(c),
        }
    }
    out.join("/")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ctx {
    Call,
    Value,
    Type,
    Macro,
    Implements,
}

const KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "dyn", "else", "enum", "extern", "false",
    "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref",
    "return", "static", "struct", "trait", "true", "type", "unsafe", "use", "where", "while",
    "Self",
];

struct RefVisitor<'a> {
    idx: &'a CrateIndex,
    module: ModKey,
    self_sym: String,
    impl_id: Option<&'a str>,
    receiver_bindings: ReceiverBindings,
    local_uses: BTreeMap<String, Vec<String>>,
    /// `use path::*;` inside the body (an inline module's `use super::*;`, a fn-local glob).
    local_globs: Vec<Vec<String>>,
    edges: BTreeSet<DependencyEdge>,
    unresolved: BTreeSet<String>,
}

impl RefVisitor<'_> {
    fn add(&mut self, to: &str, kind: EdgeKind) {
        if to != self.self_sym {
            self.edges.insert(DependencyEdge {
                to: to.to_string(),
                kind,
            });
        }
    }

    fn record_path(&mut self, path: &syn::Path, ctx: Ctx) {
        let mut segs = absolute_prefix(path.leading_colon.is_some());
        segs.extend(path.segments.iter().map(|s| s.ident.to_string()));
        self.record_segs(segs, ctx);
    }

    fn record_self_member(&mut self, name: &str, ctx: Ctx) {
        let Some(parent) = self.impl_id else { return };
        let preferred: Vec<_> = self.idx.members_named(parent, name, ctx).collect();
        if preferred.is_empty() {
            if let Some(owner) = self.idx.impl_owners.get(parent) {
                self.record_associated(owner, name, ctx);
            }
        } else {
            for item in preferred {
                self.add(&item.sym, Self::associated_edge(ctx));
            }
        }
    }

    fn associated_edge(ctx: Ctx) -> EdgeKind {
        match ctx {
            Ctx::Call => EdgeKind::Calls,
            Ctx::Type => EdgeKind::TypeRef,
            _ => EdgeKind::References,
        }
    }

    fn record_associated(&mut self, owner: &str, name: &str, ctx: Ctx) {
        let idx = self.idx;
        let Some(parents) = idx.impls_of.get(owner) else {
            return;
        };
        let mut inherent = Vec::new();
        let mut trait_members = Vec::new();
        for parent in parents {
            if idx.trait_impls.contains(parent) {
                trait_members.extend(idx.members_named(parent, name, ctx));
            } else {
                inherent.extend(idx.members_named(parent, name, ctx));
            }
        }
        if inherent.is_empty() {
            for item in trait_members {
                self.add(&item.sym, Self::associated_edge(ctx));
            }
            // Old snapshots still store their methods directly on the impl symbol.
            for parent in parents.intersection(&idx.legacy_impls) {
                self.add(parent, Self::associated_edge(ctx));
            }
        } else {
            for item in inherent {
                self.add(&item.sym, Self::associated_edge(ctx));
            }
        }
    }

    fn record_segs(&mut self, mut segs: Vec<String>, ctx: Ctx) {
        if segs.is_empty() {
            return;
        }
        if segs[0] == "Self" {
            if let Some(name) = segs.get(1) {
                self.record_self_member(name, ctx);
            }
            return;
        }
        if let Some(p) = self.local_uses.get(&segs[0]) {
            let mut full = p.clone();
            full.extend(segs.drain(1..));
            segs = full;
        }
        let pref = match ctx {
            Ctx::Call | Ctx::Value => VALUE_FIRST,
            Ctx::Type | Ctx::Implements => TYPE_FIRST,
            Ctx::Macro => MACRO_FIRST,
        };
        let resolved = self
            .idx
            .resolve_path(&self.module, &segs, pref)
            .or_else(|| {
                if matches!(segs[0].as_str(), "" | "crate" | "self" | "super") {
                    return None;
                }
                // Names brought in by a body-local glob (`mod tests { use super::*; … }`).
                self.local_globs.iter().find_map(|g| {
                    let mut full = g.clone();
                    full.extend(segs.iter().cloned());
                    self.idx
                        .resolve_path(&self.module, &full, pref)
                        .filter(|(_, n)| *n > g.len())
                        .map(|(r, n)| (r, n - g.len()))
                })
            });
        let Some((res, n)) = resolved else {
            if segs.len() == 1 && ctx != Ctx::Macro {
                self.unresolved.insert(segs[0].clone());
            }
            return;
        };
        let Res::Item(it) = res else { return };
        if n < segs.len() {
            if is_type_kind(&it.kind) {
                self.add(&it.sym, EdgeKind::TypeRef);
                self.record_associated(&it.sym, &segs[n], ctx);
            }
            return;
        }
        let kind = match ctx {
            Ctx::Implements if it.kind == "trait" => EdgeKind::Implements,
            Ctx::Implements | Ctx::Type => EdgeKind::TypeRef,
            Ctx::Call => EdgeKind::Calls,
            Ctx::Value if is_type_kind(&it.kind) => EdgeKind::TypeRef,
            Ctx::Macro | Ctx::Value => EdgeKind::References,
        };
        self.add(&it.sym, kind);
    }

    /// `syn` cannot see inside macro invocations, so scan their tokens for `a::b::c` paths.
    fn scan_tokens(&mut self, ts: TokenStream) {
        let toks: Vec<TokenTree> = ts.into_iter().collect();
        let mut i = 0;
        let mut prev_dot = false;
        while i < toks.len() {
            match &toks[i] {
                TokenTree::Group(g) => {
                    self.scan_tokens(g.stream());
                    prev_dot = false;
                    i += 1;
                }
                TokenTree::Punct(p) if p.as_char() == '$' => {
                    i += 2;
                    prev_dot = false;
                }
                TokenTree::Punct(p) => {
                    prev_dot = p.as_char() == '.';
                    i += 1;
                }
                TokenTree::Ident(id) => {
                    let mut segs = vec![id.to_string()];
                    let mut j = i + 1;
                    loop {
                        let is_sep = matches!((&toks.get(j), &toks.get(j + 1)),
                            (Some(TokenTree::Punct(a)), Some(TokenTree::Punct(b))) if a.as_char() == ':' && b.as_char() == ':');
                        if is_sep && let Some(TokenTree::Ident(n)) = toks.get(j + 2) {
                            segs.push(n.to_string());
                            j += 3;
                        } else {
                            break;
                        }
                    }
                    let ctx = match toks.get(j) {
                        Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis => {
                            Ctx::Call
                        }
                        Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace => Ctx::Type,
                        Some(TokenTree::Punct(p)) if p.as_char() == '!' => Ctx::Macro,
                        _ => Ctx::Value,
                    };
                    let kw = segs.len() == 1 && KEYWORDS.contains(&segs[0].as_str());
                    if !prev_dot && !kw {
                        self.record_segs(segs, ctx);
                    }
                    prev_dot = false;
                    i = j;
                }
                TokenTree::Literal(_) => {
                    prev_dot = false;
                    i += 1;
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for RefVisitor<'_> {
    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {}

    fn visit_item_use(&mut self, u: &'ast syn::ItemUse) {
        let mut prefix = absolute_prefix(u.leading_colon.is_some());
        let mut pairs = Vec::new();
        let mut globs = Vec::new();
        flatten_use(&u.tree, &mut prefix, &mut pairs, &mut globs);
        for (alias, p) in pairs {
            // A `use` inside a body is itself a reference to the imported item.
            self.record_segs(p.clone(), Ctx::Value);
            self.local_uses.insert(alias, p);
        }
        self.local_globs.extend(globs);
    }

    /// An inline module (`#[cfg(test)] mod tests { use super::*; … }`) is its own scope: paths
    /// inside resolve from the child module (`super::x` is the enclosing file module's `x`), and
    /// its `use`s / globs do not leak out of it.
    fn visit_item_mod(&mut self, m: &'ast syn::ItemMod) {
        let Some((_, items)) = &m.content else {
            return;
        };
        let child = self.module.child(&m.ident.to_string());
        let module = std::mem::replace(&mut self.module, child);
        let uses = std::mem::take(&mut self.local_uses);
        let globs = std::mem::take(&mut self.local_globs);
        for it in items {
            self.visit_item(it);
        }
        self.module = module;
        self.local_uses = uses;
        self.local_globs = globs;
    }

    fn visit_item_fn(&mut self, function: &'ast syn::ItemFn) {
        with_receiver_bindings(self, &function.sig, &function.block, |visitor| {
            visit::visit_item_fn(visitor, function);
        });
    }

    fn visit_impl_item_fn(&mut self, method: &'ast syn::ImplItemFn) {
        with_receiver_bindings(self, &method.sig, &method.block, |visitor| {
            visit::visit_impl_item_fn(visitor, method);
        });
    }

    fn visit_block(&mut self, block: &'ast syn::Block) {
        if self.receiver_bindings.scopes.is_empty() {
            visit::visit_block(self, block);
            return;
        }
        self.receiver_bindings.scopes.push(BTreeMap::new());
        visit::visit_block(self, block);
        self.receiver_bindings.scopes.pop();
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        // The initializer sees the previous binding. Even an untyped local shadows it afterward.
        visit::visit_local(self, local);
        if let Some((name, ty)) = receiver_binding(&local.pat) {
            record_receiver_binding(self, name, ty);
        }
    }

    fn visit_expr_call(&mut self, c: &'ast syn::ExprCall) {
        if let syn::Expr::Path(p) = &*c.func
            && p.qself.is_none()
        {
            self.record_path(&p.path, Ctx::Call);
            visit::visit_path(self, &p.path);
            for a in &c.args {
                self.visit_expr(a);
            }
            return;
        }
        visit::visit_expr_call(self, c);
    }

    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        if let syn::Expr::Path(receiver) = &*call.receiver
            && let Some(name) = receiver.path.get_ident()
        {
            let name = name.to_string();
            if name == "self" {
                self.record_self_member(&call.method.to_string(), Ctx::Call);
            } else if let Some(Some(owner)) = self
                .receiver_bindings
                .scopes
                .iter()
                .rev()
                .find_map(|scope| scope.get(&name))
                .cloned()
            {
                self.record_associated(&owner, &call.method.to_string(), Ctx::Call);
            }
        }
        visit::visit_expr_method_call(self, call);
    }

    fn visit_expr_path(&mut self, p: &'ast syn::ExprPath) {
        if p.qself.is_none() {
            self.record_path(&p.path, Ctx::Value);
        }
        visit::visit_expr_path(self, p);
    }

    fn visit_type_path(&mut self, t: &'ast syn::TypePath) {
        if t.qself.is_none() {
            self.record_path(&t.path, Ctx::Type);
        }
        visit::visit_type_path(self, t);
    }

    fn visit_expr_struct(&mut self, s: &'ast syn::ExprStruct) {
        self.record_path(&s.path, Ctx::Type);
        visit::visit_expr_struct(self, s);
    }

    fn visit_pat_struct(&mut self, s: &'ast syn::PatStruct) {
        self.record_path(&s.path, Ctx::Type);
        visit::visit_pat_struct(self, s);
    }

    fn visit_pat_tuple_struct(&mut self, s: &'ast syn::PatTupleStruct) {
        self.record_path(&s.path, Ctx::Type);
        visit::visit_pat_tuple_struct(self, s);
    }

    fn visit_trait_bound(&mut self, b: &'ast syn::TraitBound) {
        self.record_path(&b.path, Ctx::Type);
        visit::visit_trait_bound(self, b);
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        self.record_path(&m.path, Ctx::Macro);
        self.scan_tokens(m.tokens.clone());
    }
}

/// Live symbols that may be invalidated when `target`'s face changes: every symbol with a
/// resolved edge to it, plus structural children.
pub(crate) fn impacted(snap: &Snapshot, target: &str) -> BTreeSet<String> {
    snap.symbols
        .values()
        .filter(|sv| sv.alive && sv.symbol_id != target)
        .filter(|sv| {
            sv.refs
                .iter()
                .any(|e| e.to == target && e.kind != EdgeKind::Unresolved)
                || sv.parent_id.as_deref() == Some(target)
        })
        .map(|sv| sv.symbol_id.clone())
        .collect()
}

/// `display_name` of impl / item `body` re-derived, for the name consistency check.
pub(crate) fn body_display_base(item: &Item) -> Option<String> {
    Some(match item {
        Item::Fn(f) => f.sig.ident.to_string(),
        Item::Struct(s) => s.ident.to_string(),
        Item::Enum(e) => e.ident.to_string(),
        Item::Union(u) => u.ident.to_string(),
        Item::Trait(t) => t.ident.to_string(),
        Item::TraitAlias(t) => t.ident.to_string(),
        Item::Type(t) => t.ident.to_string(),
        Item::Const(c) => c.ident.to_string(),
        Item::Static(s) => s.ident.to_string(),
        Item::Mod(m) => m.ident.to_string(),
        Item::Impl(i) => crate::extract::impl_name(i),
        Item::Macro(m) => m.ident.as_ref()?.to_string(),
        _ => return None,
    })
}

#[allow(dead_code)]
pub(crate) fn self_type_name(i: &syn::ItemImpl) -> String {
    type_name(&i.self_ty)
}

/// Package dir (`""` for the repo root) of a test / example / bench / binary crate key, whose
/// code reaches the package's library by its crate name; `None` for a library crate.
fn aux_package(krate: &str) -> Option<String> {
    let comps: Vec<&str> = krate.split('/').collect();
    let i = comps
        .iter()
        .rposition(|c| matches!(*c, "tests" | "examples" | "benches" | "src"))?;
    if comps[i] == "src" && !matches!(comps.get(i + 1), Some(&"bin" | &"main.rs")) {
        return None;
    }
    Some(comps[..i].join("/"))
}

/// Library crate name of package `pkg` (relative to `root`): `[lib] name`, else `[package]
/// name`, from its `Cargo.toml` when `root` is known (`Cargo.toml` is never in the snapshot),
/// else the package directory name; `-` becomes `_`.
fn lib_crate_name(pkg: &str, root: Option<&Path>) -> Option<String> {
    if let Some(root) = root
        && let Ok(toml) = std::fs::read_to_string(root.join(pkg).join("Cargo.toml"))
        && let Some(name) = manifest_lib_name(&toml)
    {
        return Some(name);
    }
    let dir = if pkg.is_empty() {
        root?.file_name()?.to_string_lossy().into_owned()
    } else {
        pkg.rsplit('/').next()?.to_string()
    };
    Some(dir.replace('-', "_"))
}

/// `[lib] name`, else `[package] name`, of a `Cargo.toml` (a line scan; no TOML dependency).
pub(crate) fn manifest_lib_name(toml: &str) -> Option<String> {
    let mut section = String::new();
    let (mut package, mut lib) = (None, None);
    for line in toml.lines() {
        let l = line.trim();
        if l.starts_with('[') {
            section = l.trim_matches(['[', ']', ' ']).to_string();
            continue;
        }
        let Some((key, value)) = l.split_once('=') else {
            continue;
        };
        if key.trim() != "name" {
            continue;
        }
        let value = value.split('#').next().unwrap_or("").trim();
        let value = value.trim_matches(['"', '\'']).to_string();
        match section.as_str() {
            "package" => package = Some(value),
            "lib" => lib = Some(value),
            _ => {}
        }
    }
    lib.or(package)
        .filter(|n| !n.is_empty())
        .map(|n| n.replace('-', "_"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::import::build_snapshot;
    use std::fmt::Write as _;

    fn files(list: &[(String, String)]) -> Snapshot {
        build_snapshot(list)
    }

    fn sym<'a>(snap: &'a Snapshot, path: &str, name: &str) -> &'a SymbolVersion {
        snap.symbols
            .values()
            .find(|s| s.display_name == name && snap.containers[&s.container_id].path_meta == path)
            .unwrap_or_else(|| panic!("no {name} in {path}"))
    }

    fn calls(sv: &SymbolVersion) -> BTreeSet<String> {
        sv.refs
            .iter()
            .filter(|e| e.kind == EdgeKind::Calls)
            .map(|e| e.to.clone())
            .collect()
    }

    /// Best of `n` runs, in milliseconds (debug builds under a parallel test runner are noisy).
    fn best_ms(n: usize, mut f: impl FnMut()) -> f64 {
        (0..n)
            .map(|_| {
                let t = crate::check::monotonic_now();
                f();
                t.elapsed().as_secs_f64() * 1000.0
            })
            .fold(f64::INFINITY, f64::min)
    }

    #[test]
    fn resolves_associated_calls_to_method_children() {
        let path = "src/lib.rs";
        let snap = files(&[(
            path.into(),
            concat!(
                "struct Foo;\n",
                "impl Foo { fn first(&self) { Self::second(); self.third(); } }\n",
                "impl Foo { fn second() {} fn third(&self) {} }\n",
                "fn second() {}\n",
                "fn caller() { Foo::first(&Foo); second(); }\n",
            )
            .into(),
        )]);
        let first = sym(&snap, path, "first");
        let third = sym(&snap, path, "third");
        let second = snap
            .symbols
            .values()
            .find(|sv| sv.display_name == "second" && sv.parent_id == third.parent_id)
            .unwrap();
        let free = snap
            .symbols
            .values()
            .find(|sv| sv.display_name == "second" && sv.parent_id.is_none())
            .unwrap();
        assert_eq!(
            calls(first),
            BTreeSet::from([second.symbol_id.clone(), third.symbol_id.clone()])
        );
        assert_eq!(
            calls(sym(&snap, path, "caller")),
            BTreeSet::from([first.symbol_id.clone(), free.symbol_id.clone()])
        );
        assert_eq!(
            impacted(&snap, &second.symbol_id),
            BTreeSet::from([first.symbol_id.clone()])
        );
    }

    #[test]
    fn symbols_by_container_matches_container_symbols() {
        let snap = files(&[
            (
                "src/lib.rs".into(),
                "pub mod a;\nfn z() {}\nfn y() {}\n".into(),
            ),
            ("src/a.rs".into(), "pub fn b() {}\npub struct C;\n".into()),
        ]);
        let grouped = snap.symbols_by_container();
        for cid in snap.containers.keys() {
            let want: Vec<&str> = snap
                .container_symbols(cid)
                .iter()
                .map(|s| s.symbol_id.as_str())
                .collect();
            let got: Vec<&str> = grouped
                .get(cid.as_str())
                .into_iter()
                .flatten()
                .map(|s| s.symbol_id.as_str())
                .collect();
            assert_eq!(got, want, "{cid}");
        }
    }

    #[test]
    fn cyclic_globs_terminate_with_exact_results() {
        let snap = files(&[
            ("src/lib.rs".into(), "pub mod a;\npub mod b;\npub mod user;\n".into()),
            ("src/a.rs".into(), "pub use super::b::*;\n\npub fn in_a() {}\n".into()),
            ("src/b.rs".into(), "pub use super::a::*;\n\npub fn in_b() {}\n".into()),
            (
                "src/user.rs".into(),
                "use crate::a::*;\n\npub fn f() {\n    in_a();\n    in_b();\n    not_anywhere();\n}\n"
                    .into(),
            ),
        ]);
        let f = sym(&snap, "src/user.rs", "f");
        let want: BTreeSet<String> = [
            sym(&snap, "src/a.rs", "in_a").symbol_id.clone(),
            sym(&snap, "src/b.rs", "in_b").symbol_id.clone(),
        ]
        .into_iter()
        .collect();
        assert_eq!(calls(f), want);
        let idx = CrateIndex::build(&snap);
        let (_, unresolved) = idx.refs_for(f);
        assert_eq!(
            unresolved.into_iter().collect::<Vec<_>>(),
            vec!["not_anywhere".to_string()]
        );
    }

    #[test]
    fn explicit_use_cycles_are_cut_not_followed() {
        let snap = files(&[
            ("src/lib.rs".into(), "pub mod a;\npub mod b;\n".into()),
            (
                "src/a.rs".into(),
                "pub use crate::b::X;\n\npub fn fa() { X(); }\n".into(),
            ),
            (
                "src/b.rs".into(),
                "pub use crate::a::X;\n\npub fn fb() { X(); }\n".into(),
            ),
        ]);
        let idx = CrateIndex::build(&snap);
        let (edges, _) = idx.refs_for(sym(&snap, "src/a.rs", "fa"));
        assert!(edges.is_empty(), "{edges:?}");
    }

    /// 15 modules that each glob-import all 14 others: the old resolver explored up to 14^12
    /// paths per failed lookup.
    #[test]
    fn dense_glob_mesh_resolves_fast_and_exactly() {
        const N: usize = 15;
        let mut list = vec![(
            "src/lib.rs".to_string(),
            (0..N).fold(String::new(), |mut lib, i| {
                _ = writeln!(lib, "pub mod m{i};");
                lib
            }) + "pub mod user;\n",
        )];
        for i in 0..N {
            let globs = (0..N)
                .filter(|j| *j != i)
                .fold(String::new(), |mut globs, j| {
                    _ = writeln!(globs, "pub use super::m{j}::*;");
                    globs
                });
            list.push((
                format!("src/m{i}.rs"),
                format!("{globs}\npub fn f{i}() {{}}\n"),
            ));
        }
        let mut body = String::from("use crate::m0::*;\n\npub fn user() {\n");
        for i in 0..N {
            _ = writeln!(body, "    f{i}();");
        }
        for k in 0..20 {
            _ = writeln!(body, "    missing_{k}();\n    let _ = String::new();");
        }
        body.push_str("}\n");
        list.push(("src/user.rs".into(), body));
        let snap = files(&list);
        let user = sym(&snap, "src/user.rs", "user");
        let want: BTreeSet<String> = (0..N)
            .map(|i| {
                sym(&snap, &format!("src/m{i}.rs"), &format!("f{i}"))
                    .symbol_id
                    .clone()
            })
            .collect();
        assert_eq!(calls(user), want, "every f_i resolved through the mesh");

        let idx = CrateIndex::build(&snap);
        idx.probes.set(0);
        let (edges, unresolved) = idx.refs_for(user);
        assert_eq!(edges.len(), N);
        assert_eq!(unresolved.len(), 20, "{unresolved:?}"); // missing_0..19
        // Each distinct name visits each of the N+2 modules at most once.
        assert!(
            idx.probes.get() <= (N + 2) * (N + 21),
            "probes {}",
            idx.probes.get()
        );
        // A second pass is answered from the memo: zero module visits.
        idx.probes.set(0);
        let _ = idx.refs_for(user);
        assert_eq!(idx.probes.get(), 0, "memoized");

        // Cold resolution (fresh index, empty memo) of every name in `user`.
        let indexes: Vec<CrateIndex> = (0..7).map(|_| CrateIndex::build(&snap)).collect();
        let mut it = indexes.iter();
        let ms = best_ms(7, || {
            let _ = it.next().unwrap().refs_for(user);
        });
        eprintln!("dense glob mesh: cold refs_for {ms:.3} ms");
        // The probe bound above is the exact algorithmic guard. Wall clock only catches gross
        // blowups (the old resolver took seconds). Hosted CI is noisy: best-of-7 was 5.8 ms on
        // GitHub's Ubuntu runner and ~4.4 ms on a dev laptop in debug, so a 5 ms ceiling flaked
        // (issue #76).
        assert!(ms < 50.0, "dense glob mesh resolution took {ms:.2} ms");
        let build_ms = best_ms(5, || {
            let _ = CrateIndex::build(&snap);
        });
        eprintln!("dense glob mesh: CrateIndex::build {build_ms:.3} ms");
        assert!(
            build_ms < 50.0,
            "dense glob mesh index build took {build_ms:.2} ms"
        );
    }

    /// Worth's `freshness.rs`: `#[cfg(test)] mod tests` referencing the enclosing module's fn via
    /// `use super::*;` and via `use super::normalize_newlines;` (inside `assert_eq!` too).
    #[test]
    fn inline_test_modules_resolve_super_imports_and_globs() {
        let freshness = "pub fn normalize_newlines(s: &str) -> String {\n    s.replace(\"\\r\\n\", \"\\n\")\n}\n\n\
            pub fn check_freshness() -> String {\n    normalize_newlines(\"x\")\n}\n\n\
            #[cfg(test)]\nmod tests {\n    use super::*;\n\n    #[test]\n    fn glob() {\n        \
            assert_eq!(normalize_newlines(\"a\"), \"a\");\n    }\n}\n\n\
            #[cfg(test)]\nmod named {\n    use super::normalize_newlines;\n\n    #[test]\n    fn direct() {\n        \
            let _ = normalize_newlines(\"a\");\n    }\n\n    mod deeper {\n        \
            pub fn f() {\n            super::super::normalize_newlines(\"b\");\n        }\n    }\n}\n";
        let snap = files(&[
            ("src/lib.rs".into(), "pub mod freshness;\n".into()),
            ("src/freshness.rs".into(), freshness.into()),
        ]);
        let target = sym(&snap, "src/freshness.rs", "normalize_newlines")
            .symbol_id
            .clone();
        for m in ["tests", "named"] {
            let sv = sym(&snap, "src/freshness.rs", m);
            assert!(
                calls(sv).contains(&target),
                "{m} calls normalize_newlines: {:?}",
                sv.refs
            );
        }
        let named = sym(&snap, "src/freshness.rs", "named");
        assert!(
            named
                .refs
                .iter()
                .any(|e| e.to == target && e.kind == EdgeKind::References),
            "`use super::normalize_newlines;` is itself a reference"
        );
        let impacted = impacted(&snap, &target);
        for m in ["tests", "named", "check_freshness"] {
            assert!(
                impacted.contains(&sym(&snap, "src/freshness.rs", m).symbol_id),
                "{m} impacted by normalize_newlines: {impacted:?}"
            );
        }
        // An inline module's imports stay inside it: the file module still resolves its own
        // names, and nothing from `tests` is left unresolved.
        let idx = CrateIndex::build(&snap);
        let (_, unresolved) = idx.refs_for(sym(&snap, "src/freshness.rs", "tests"));
        assert!(!unresolved.contains("normalize_newlines"), "{unresolved:?}");
    }

    /// `n` modules: each globs a shared prelude, imports its predecessor, and calls into both.
    fn synthetic_crate(n: usize) -> Snapshot {
        let mut lib = String::from("pub mod prelude;\n");
        for i in 0..n {
            _ = writeln!(lib, "pub mod m{i};");
        }
        let mut list = vec![
            ("src/lib.rs".to_string(), lib),
            (
                "src/prelude.rs".to_string(),
                "pub use crate::m0::*;\n\npub struct Shared;\n\npub fn shared() {}\n".into(),
            ),
        ];
        for i in 0..n {
            let prev = i.saturating_sub(1);
            list.push((
                format!("src/m{i}.rs"),
                format!(
                    "use crate::prelude::*;\nuse crate::m{prev}::g{prev};\n\n\
                     pub struct S{i}(Shared);\n\n\
                     pub fn g{i}() -> Option<String> {{\n    shared();\n    g{prev}();\n    \
                     let _ = Vec::<u8>::new();\n    missing_{i}();\n    None\n}}\n\n\
                     impl S{i} {{\n    pub fn new() -> Self {{\n        S{i}(Shared)\n    }}\n}}\n"
                ),
            ));
        }
        files(&list)
    }

    #[test]
    fn crate_index_build_and_refs_stay_linear() {
        let work = |snap: &Snapshot| {
            let idx = CrateIndex::build(snap);
            let mut edges = 0;
            for sv in snap.symbols.values() {
                edges += idx.refs_for(sv).0.len();
            }
            (idx.probes.get(), edges)
        };
        let small = synthetic_crate(500);
        let large = synthetic_crate(2000);
        let (p_small, e_small) = work(&small);
        let (p_large, e_large) = work(&large);
        assert!(e_large >= 4 * e_small - 16, "edges {e_small} -> {e_large}");
        // Deterministic work bound: 4x the crate is (about) 4x the lookups, never 16x.
        assert!(
            p_large <= 5 * p_small,
            "module visits {p_small} -> {p_large}: super-linear"
        );
        let t_small = best_ms(3, || {
            work(&small);
        });
        let t_large = best_ms(3, || {
            work(&large);
        });
        assert!(
            t_large < 8.0 * t_small.max(1.0),
            "build + refs_for: {t_small:.1} ms -> {t_large:.1} ms for 4x the containers"
        );
    }

    fn calls_target(snap: &Snapshot, from_path: &str, from: &str, to_path: &str, to: &str) -> bool {
        calls(sym(snap, from_path, from)).contains(&sym(snap, to_path, to).symbol_id)
    }

    /// `tests/*.rs`, `examples/`, `src/bin/` and a `src/main.rs` next to `src/lib.rs` reach the
    /// library by the crate name of `Cargo.toml` (`-` -> `_`), including re-exports.
    #[test]
    fn integration_tests_examples_and_bins_resolve_the_library_by_crate_name() {
        let root = std::env::temp_dir().join(format!("sace-rs-crate-name-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("Cargo.toml"), "[package]\nname = \"my-crate\"\n").unwrap();
        let list: Vec<(String, String)> = [
            ("src/lib.rs", "pub mod util;\npub use util::helper;\n\npub fn foo(x: u32) -> u32 {\n    x\n}\n"),
            ("src/util.rs", "pub fn helper() {}\n"),
            ("src/main.rs", "fn main() {\n    my_crate::foo(4);\n}\n"),
            ("src/bin/tool.rs", "fn main() {\n    my_crate::foo(3);\n}\n"),
            ("examples/demo.rs", "fn main() {\n    my_crate::foo(2);\n}\n"),
            (
                "tests/api.rs",
                "use my_crate::foo;\n\n#[test]\nfn t() {\n    assert_eq!(foo(1), 1);\n    my_crate::helper();\n    my_crate::util::helper();\n}\n",
            ),
        ]
        .iter()
        .map(|(p, t)| (p.to_string(), t.to_string()))
        .collect();
        let snap = crate::import::build_snapshot_in(&list, Some(&root));
        for (path, f) in [
            ("tests/api.rs", "t"),
            ("examples/demo.rs", "main"),
            ("src/bin/tool.rs", "main"),
            ("src/main.rs", "main"),
        ] {
            assert!(
                calls_target(&snap, path, f, "src/lib.rs", "foo"),
                "{path}: {:?}",
                sym(&snap, path, f).refs
            );
        }
        assert!(
            calls_target(&snap, "tests/api.rs", "t", "src/util.rs", "helper"),
            "re-export + module path"
        );
        let foo = sym(&snap, "src/lib.rs", "foo").symbol_id.clone();
        let hit = impacted(&snap, &foo);
        assert!(
            hit.contains(&sym(&snap, "tests/api.rs", "t").symbol_id),
            "{hit:?}"
        );
        let api = &snap.containers[&sym(&snap, "tests/api.rs", "t").container_id];
        assert!(
            api.dep_order
                .iter()
                .any(|d| d.container_id == "ctr_src_lib"),
            "{:?}",
            api.dep_order
        );
        // Without the manifest (and a root package), the name is unknown: no guessed edges.
        let blind = build_snapshot(&list);
        assert!(!calls_target(
            &blind,
            "tests/api.rs",
            "t",
            "src/lib.rs",
            "foo"
        ));
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn nested_packages_take_the_crate_name_from_the_dir_or_the_lib_section() {
        let snap = files(&[
            (
                "crates/widget-kit/src/lib.rs".into(),
                "pub fn w() {}\n".into(),
            ),
            (
                "crates/widget-kit/tests/it.rs".into(),
                "#[test]\nfn t() {\n    widget_kit::w();\n}\n".into(),
            ),
        ]);
        assert!(calls_target(
            &snap,
            "crates/widget-kit/tests/it.rs",
            "t",
            "crates/widget-kit/src/lib.rs",
            "w"
        ));
        assert_eq!(
            manifest_lib_name(
                "[package]\nname = \"a-b\"\n\n[lib]\nname = \"custom\"\npath = \"src/x.rs\"\n"
            )
            .as_deref(),
            Some("custom")
        );
        assert_eq!(
            manifest_lib_name("[package]\nname = \"x-y\" # comment\n").as_deref(),
            Some("x_y")
        );
        assert_eq!(manifest_lib_name("[dependencies]\nname = \"z\"\n"), None);
        let key = |p: &str| module_key_for_path(p);
        assert_eq!(key("crates/x/tests/api.rs").krate, "crates/x/tests/api.rs");
        assert_eq!(key("crates/x/tests/it/main.rs").krate, "crates/x/tests/it");
        assert!(key("crates/x/tests/it/main.rs").path.is_empty());
        assert_eq!(
            key("crates/x/tests/it/common.rs").path,
            vec!["common".to_string()]
        );
        assert_eq!(
            aux_package("crates/x/tests/api.rs").as_deref(),
            Some("crates/x")
        );
        assert_eq!(aux_package("src/bin/tool.rs").as_deref(), Some(""));
        assert_eq!(aux_package("crates/x/src"), None);
    }

    /// A file reached through an out-of-line `#[cfg(test)] mod tests;` resolves `super::*`,
    /// `super::x` and `crate::x` back to the enclosing module.
    #[test]
    fn out_of_line_cfg_test_module_resolves_super_glob_and_crate_paths() {
        let snap = files(&[
            (
                "src/lib.rs".into(),
                "pub fn foo() {}\n\npub fn bar() {}\n\n#[cfg(test)]\nmod tests;\n".into(),
            ),
            (
                "src/tests.rs".into(),
                "use super::*;\n\n#[test]\nfn t() {\n    foo();\n    super::bar();\n    crate::foo();\n}\n".into(),
            ),
        ]);
        assert!(calls_target(
            &snap,
            "src/tests.rs",
            "t",
            "src/lib.rs",
            "foo"
        ));
        assert!(calls_target(
            &snap,
            "src/tests.rs",
            "t",
            "src/lib.rs",
            "bar"
        ));
    }
}

#[cfg(test)]
mod workspace_dependency_tests {
    use super::{EdgeKind, impacted};
    use crate::import::import_repo;

    #[test]
    fn workspace_dependency_edges_follow_cargo_names_and_renames() {
        let root = std::env::temp_dir().join(format!(
            "sace-rs-workspace-dependencies-{}",
            std::process::id()
        ));
        for (path, source) in [
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"util\", \"types\", \"client\", \"unrelated\"]\nresolver = \"2\"\n",
            ),
            (
                "util/Cargo.toml",
                "[package]\nname = \"math-kit\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            ("util/src/lib.rs", "pub fn add() {}\n"),
            (
                "types/Cargo.toml",
                "[package]\nname = \"data-kit\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[lib]\nname = \"actual_types\"\npath = \"code/entry.rs\"\n",
            ),
            ("types/code/entry.rs", "pub mod api;\n"),
            (
                "types/code/api.rs",
                "pub struct Record;\npub fn read() {}\n",
            ),
            (
                "client/Cargo.toml",
                "[package]\nname = \"client\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nmath-kit = { path = \"../util\" }\nrecord-api = { package = \"data-kit\", path = \"../types\" }\n",
            ),
            (
                "client/src/lib.rs",
                "extern crate record_api as local_types;\nuse ::record_api::api::Record;\n\npub fn consume(_: Record) {\n    math_kit::add();\n    local_types::api::read();\n}\n",
            ),
            (
                "unrelated/Cargo.toml",
                "[package]\nname = \"unrelated\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            (
                "unrelated/src/lib.rs",
                "pub fn missing_dependency() { math_kit::add(); }\n",
            ),
        ] {
            let file = root.join(path);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, source).unwrap();
        }
        let snapshot = import_repo(&root).unwrap();
        std::fs::remove_dir_all(&root).unwrap();
        let find = |name| {
            snapshot
                .symbols
                .values()
                .find(|symbol| symbol.display_name == name)
                .unwrap()
        };
        let caller = find("consume");
        for (target, kind) in [
            ("add", EdgeKind::Calls),
            ("read", EdgeKind::Calls),
            ("Record", EdgeKind::TypeRef),
        ] {
            let target = find(target);
            assert!(
                caller
                    .refs
                    .iter()
                    .any(|edge| edge.to == target.symbol_id && edge.kind == kind),
                "{caller:?} -> {target:?}"
            );
            assert!(impacted(&snapshot, &target.symbol_id).contains(&caller.symbol_id));
        }
        let record = find("Record");
        assert!(
            snapshot.containers[&caller.container_id]
                .dep_order
                .iter()
                .any(|entry| entry.container_id == record.container_id)
        );
        assert!(
            !impacted(&snapshot, &find("add").symbol_id)
                .contains(&find("missing_dependency").symbol_id)
        );
    }
}

#[derive(Default)]
struct ReceiverBindings {
    scopes: Vec<BTreeMap<String, Option<String>>>,
    type_parameters: BTreeSet<String>,
    indirect_names: BTreeSet<String>,
}

/// Patterns introduced by match arms, closures and other scopes that the resolver does not
/// model explicitly. An ambiguous name stays unresolved throughout the containing function.
#[derive(Default)]
struct IndirectReceiverBindings(BTreeSet<String>);

impl<'ast> Visit<'ast> for IndirectReceiverBindings {
    fn visit_item(&mut self, _: &'ast Item) {}

    fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
        self.0.insert(pat.ident.to_string());
        visit::visit_pat_ident(self, pat);
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        if receiver_binding(&local.pat).is_none() {
            self.visit_pat(&local.pat);
        }
        if let Some(init) = &local.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
    }
}

fn receiver_binding(pat: &syn::Pat) -> Option<(&syn::Ident, Option<&syn::Type>)> {
    let (pat, ty) = match pat {
        syn::Pat::Type(typed) => (typed.pat.as_ref(), Some(typed.ty.as_ref())),
        _ => (pat, None),
    };
    if let syn::Pat::Ident(binding) = pat
        && binding.subpat.is_none()
    {
        Some((&binding.ident, ty))
    } else {
        None
    }
}

fn declared_receiver_owner(visitor: &RefVisitor<'_>, ty: &syn::Type) -> Option<String> {
    let path = match ty {
        syn::Type::Reference(reference) => {
            return declared_receiver_owner(visitor, &reference.elem);
        }
        syn::Type::Paren(paren) => return declared_receiver_owner(visitor, &paren.elem),
        syn::Type::Group(group) => return declared_receiver_owner(visitor, &group.elem),
        syn::Type::Path(path) if path.qself.is_none() => &path.path,
        _ => return None,
    };
    if let Some(name) = path.get_ident() {
        if name == "Self" {
            return visitor
                .impl_id
                .and_then(|parent| visitor.idx.impl_owners.get(parent))
                .cloned();
        }
        if visitor
            .receiver_bindings
            .type_parameters
            .contains(&name.to_string())
        {
            return None;
        }
    }
    let mut segments = absolute_prefix(path.leading_colon.is_some());
    segments.extend(
        path.segments
            .iter()
            .map(|segment| segment.ident.to_string()),
    );
    if let Some(alias) = visitor.local_uses.get(segments.first()?) {
        segments.splice(..1, alias.iter().cloned());
    }
    let (Res::Item(item), matched) =
        visitor
            .idx
            .resolve_path(&visitor.module, &segments, TYPE_FIRST)?
    else {
        return None;
    };
    (matched == segments.len() && is_type_kind(&item.kind)).then_some(item.sym)
}

fn record_receiver_binding(
    visitor: &mut RefVisitor<'_>,
    name: &syn::Ident,
    ty: Option<&syn::Type>,
) {
    let name = name.to_string();
    if visitor.receiver_bindings.scopes.is_empty()
        || visitor.receiver_bindings.indirect_names.contains(&name)
    {
        return;
    }
    let owner = ty.and_then(|ty| declared_receiver_owner(visitor, ty));
    if let Some(scope) = visitor.receiver_bindings.scopes.last_mut() {
        scope.insert(name, owner);
    }
}

fn with_receiver_bindings(
    visitor: &mut RefVisitor<'_>,
    signature: &syn::Signature,
    body: &syn::Block,
    walk: impl FnOnce(&mut RefVisitor<'_>),
) {
    let mut indirect = IndirectReceiverBindings::default();
    indirect.visit_block(body);
    let bindings = ReceiverBindings {
        scopes: vec![BTreeMap::new()],
        type_parameters: signature
            .generics
            .type_params()
            .map(|param| param.ident.to_string())
            .collect(),
        indirect_names: indirect.0,
    };
    let previous = std::mem::replace(&mut visitor.receiver_bindings, bindings);
    for arg in &signature.inputs {
        if let syn::FnArg::Typed(arg) = arg
            && let Some((name, _)) = receiver_binding(&arg.pat)
        {
            record_receiver_binding(visitor, name, Some(&arg.ty));
        }
    }
    walk(visitor);
    visitor.receiver_bindings = previous;
}
