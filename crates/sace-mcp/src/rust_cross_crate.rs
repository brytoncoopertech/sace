//! Cross-crate soundness of Rust impact selection.
//!
//! The Rust adapter resolves workspace dependency edges (`lib_a::f`, `use lib_a::f as g`, `pub use`
//! re-exports, globs) when it imports with the Cargo workspace, and records every crate's
//! workspace dependencies in its containers' `dep_order`. The reverse walk then reaches callers in
//! dependent crates through ordinary edges, so a `pub` item of a library crate no longer forces a
//! full run by itself. What the graph cannot vouch for still fails closed, per library package `P`
//! whose crate-visible items the walk visited:
//!
//! 1. the graph holds no resolved cross-crate dependency at all (a synthetic or legacy snapshot,
//!    or an import without `Cargo.toml` / `cargo metadata`): nothing says who uses `P`;
//! 2. `P` has dependent crates and a visited item is a macro (`macro_rules!` / `#[proc_macro*]`),
//!    a trait or a trait impl: macro expansion sites and trait-method calls (the trait is in scope
//!    through a file-level `use`, never a symbol edge) are invisible to the graph;
//! 3. another crate glob-imports `P` (`use p::*`, `use p::prelude::*`). A glob through a renamed
//!    dependency still resolves as edges, and the trait / macro items it could bring into scope
//!    are rule 2;
//! 4. a visited `pub` method's name is called with method syntax (`.name(`) by a symbol of
//!    another crate that the walk did not reach;
//! 5. a symbol of another crate that the walk did not reach names a visited item through a `p::`
//!    path, or a file of another crate imports one from `p` without a resolved dependency on it
//!    (an edge the adapter could not resolve: generated modules, renamed or unknown packages).
//!
//! Unresolved edges naming a visited symbol are checked separately by the engine
//! (`coverage_gap`).

use crate::runner_impact::impl_type_names;
use sace_engine::{ObjectStore, StoreError};
use sace_model::{Container, EdgeKind, SymbolId, SymbolVersion};
use std::collections::{BTreeMap, BTreeSet};

/// At most this many distinct visited `pub` method names are checked for hidden method calls;
/// beyond it the plan falls back.
pub(crate) const MAX_METHOD_NAMES: usize = 256;

/// Package prefix (`""` or `crates/x/`) of a Rust LIBRARY source file `path` (`<pkg>src/...`),
/// or `None` for files outside a `src/` dir (integration tests, benches, examples, build scripts),
/// which no other crate can import.
pub(crate) fn rust_src_package(path: &str) -> Option<&str> {
    let at = if path.starts_with("src/") {
        0
    } else {
        path.find("/src/")? + 1
    };
    Some(&path[..at])
}

/// Package prefix (`""` or `crates/x/`) of any Rust source `path`: the directory holding its last
/// `src/` component, else its last `tests/` / `examples/` / `benches/` component, else the
/// directory of a `build.rs`. `None` for a file outside every Cargo target layout.
pub(crate) fn rust_package(path: &str) -> Option<&str> {
    let comps: Vec<&str> = path.split('/').collect();
    let (file, dirs) = comps.split_last()?;
    let at = dirs.iter().rposition(|c| *c == "src").or_else(|| {
        dirs.iter()
            .rposition(|c| matches!(*c, "tests" | "examples" | "benches"))
    });
    let len = match at {
        Some(i) => dirs[..i].iter().map(|c| c.len() + 1).sum(),
        None if *file == "build.rs" => path.len() - file.len(),
        None => return None,
    };
    Some(&path[..len])
}

/// The identifier other crates most likely name package `pkg` by (`crates/sace-mcp/` ->
/// `sace_mcp`), or `None` for the root package (its directory name is not in the graph).
fn crate_ident(pkg: &str) -> Option<String> {
    let dir = pkg.trim_end_matches('/').rsplit('/').next()?;
    (!dir.is_empty()).then(|| dir.replace('-', "_"))
}

/// A display name without the adapter's `#n` duplicate suffix.
fn base_name(display: &str) -> &str {
    display
        .rsplit_once('#')
        .filter(|(_, n)| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        .map_or(display, |(name, _)| name)
}

fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Byte offsets right after each whole-word occurrence of `word` in `text`.
fn word_ends<'t>(text: &'t str, word: &'t str) -> impl Iterator<Item = usize> + 't {
    text.match_indices(word).filter_map(move |(at, _)| {
        let end = at + word.len();
        let before = text[..at]
            .chars()
            .next_back()
            .is_none_or(|c| !is_ident_char(c));
        let after = text[end..].chars().next().is_none_or(|c| !is_ident_char(c));
        (before && after).then_some(end)
    })
}

/// Identifiers of the path / use-tree starting at `rest` (`a::b::{c, d::e}`), stopping at the
/// first character that cannot continue it.
fn path_words(rest: &str) -> BTreeSet<&str> {
    let end = rest
        .find(|c: char| !(is_ident_char(c) || matches!(c, ':' | '{' | '}' | ',' | '*' | ' ')))
        .unwrap_or(rest.len());
    rest[..end]
        .split(|c: char| !is_ident_char(c))
        .filter(|w| !w.is_empty())
        .collect()
}

/// `use` statements of Rust `text`, from the word `use` to the next `;` (string literals and
/// comments included: a spurious match only makes the check more conservative).
fn use_statements(text: &str) -> impl Iterator<Item = &str> {
    word_ends(text, "use").map(move |end| {
        let stop = text[end..].find(';').map_or(text.len(), |i| end + i);
        &text[end..stop]
    })
}

/// The first path segment of a use tree (`::a::b` -> `a`, `{a::*}` -> `""`).
fn use_root(tree: &str) -> &str {
    let tree = tree.trim_start();
    let tree = tree.strip_prefix("::").unwrap_or(tree).trim_start();
    let end = tree.find(|c: char| !is_ident_char(c)).unwrap_or(tree.len());
    &tree[..end]
}

/// One Rust workspace as the graph sees it.
struct Workspace<'a> {
    /// Rust containers by id.
    containers: BTreeMap<&'a str, &'a Container>,
    /// Package of each Rust container in a Cargo target layout.
    package_of: BTreeMap<&'a str, &'a str>,
    /// Package -> the packages it reaches through resolved `dep_order` entries.
    deps: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

impl<'a> Workspace<'a> {
    fn new(all: &'a [Container]) -> Self {
        let containers: BTreeMap<&str, &Container> = all
            .iter()
            .filter(|c| c.language == "rust" || crate::runner_port::has_ext(&c.path_meta, &["rs"]))
            .map(|c| (c.container_id.as_str(), c))
            .collect();
        let package_of: BTreeMap<&str, &str> = containers
            .iter()
            .filter_map(|(id, c)| Some((*id, rust_package(&c.path_meta)?)))
            .collect();
        let mut deps: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for (id, c) in &containers {
            let Some(from) = package_of.get(id) else {
                continue;
            };
            for entry in &c.dep_order {
                if let Some(to) = package_of.get(entry.container_id.as_str())
                    && to != from
                {
                    deps.entry(from).or_default().insert(to);
                }
            }
        }
        Self {
            containers,
            package_of,
            deps,
        }
    }

    fn path(&self, container_id: &str) -> &'a str {
        self.containers
            .get(container_id)
            .map_or("", |c| c.path_meta.as_str())
    }

    fn package(&self, container_id: &str) -> Option<&'a str> {
        self.package_of.get(container_id).copied()
    }

    /// Whether `container` has a resolved `dep_order` entry into package `to`.
    fn depends(&self, container: &Container, to: &str) -> bool {
        container
            .dep_order
            .iter()
            .any(|entry| self.package(&entry.container_id) == Some(to))
    }

    /// Whether the symbol in `container_id` belongs to a crate other than `pkg`'s.
    fn foreign(&self, container_id: &str, pkg: &str) -> bool {
        self.containers.contains_key(container_id) && self.package(container_id) != Some(pkg)
    }
}

/// `Some(reason)` when a caller of a visited crate-visible Rust item may hide in another
/// workspace crate (see the module docs). `exported`: library package -> visited items.
pub(crate) fn cross_crate_gap(
    store: &dyn ObjectStore,
    snapshot_id: &str,
    exported: &BTreeMap<String, Vec<SymbolVersion>>,
    visited: &BTreeSet<SymbolId>,
) -> Result<Option<String>, StoreError> {
    if exported.is_empty() {
        return Ok(None);
    }
    let all = store.list_containers_in_snapshot(snapshot_id, "")?;
    let ws = Workspace::new(&all);
    for (pkg, items) in exported {
        let check = PackageCheck {
            store,
            snapshot_id,
            ws: &ws,
            pkg,
            visited,
        };
        if let Some(reason) = check.gap(items)? {
            return Ok(Some(reason));
        }
    }
    Ok(None)
}

/// The cross-crate checks of one library package.
struct PackageCheck<'s> {
    store: &'s dyn ObjectStore,
    snapshot_id: &'s str,
    ws: &'s Workspace<'s>,
    pkg: &'s str,
    visited: &'s BTreeSet<SymbolId>,
}

impl PackageCheck<'_> {
    fn shown(&self) -> &str {
        if self.pkg.is_empty() { "." } else { self.pkg }
    }

    fn gap(&self, items: &[SymbolVersion]) -> Result<Option<String>, StoreError> {
        let pkg = self.pkg;
        let library = self
            .ws
            .containers
            .values()
            .any(|c| c.path_meta == format!("{pkg}src/lib.rs"));
        // Binary targets (`src/main.rs`, `src/bin/**`) are their own crates: nothing imports them.
        let items: Vec<&SymbolVersion> = items
            .iter()
            .filter(|sv| {
                let path = self.ws.path(&sv.container_id);
                path != format!("{pkg}src/main.rs") && !path.starts_with(&format!("{pkg}src/bin/"))
            })
            .collect();
        let Some(first) = items.first() else {
            return Ok(None);
        };
        let others: BTreeSet<&str> = self
            .ws
            .package_of
            .values()
            .copied()
            .filter(|p| *p != pkg)
            .collect();
        if !library || others.is_empty() {
            return Ok(None);
        }
        let shown = self.shown();
        if self.ws.deps.is_empty() {
            return Ok(Some(format!(
                "`pub` item `{}` of library package `{shown}` may be used by other workspace \
                 crates, whose cross-crate edges the graph does not resolve",
                first.display_name
            )));
        }
        let dependents: BTreeSet<&str> = others
            .iter()
            .copied()
            .filter(|q| self.ws.deps.get(q).is_some_and(|d| d.contains(pkg)))
            .collect();
        if let Some(q) = dependents.first()
            && let Some(reason) = opaque_item(&items, shown, q)
        {
            return Ok(Some(reason));
        }
        let ident = crate_ident(pkg);
        if let Some(reason) = self.glob_import(ident.as_deref())? {
            return Ok(Some(reason));
        }
        if let Some(reason) = self.method_calls(&items)? {
            return Ok(Some(reason));
        }
        if let Some(ident) = ident {
            return self.unresolved_paths(&items, &ident);
        }
        Ok(None)
    }

    /// Rule 3: a glob import of this package in another crate (file-level or in a body).
    fn glob_import(&self, ident: Option<&str>) -> Result<Option<String>, StoreError> {
        let pkg = self.pkg;
        let hazard = |text: &str, container: &Container| {
            use_statements(text).find_map(|tree| {
                // A root the scan cannot name (`use {a::*};`) counts when the file depends on us.
                let root = use_root(tree);
                let names_us =
                    ident == Some(root) || (root.is_empty() && self.ws.depends(container, pkg));
                (tree.contains('*') && names_us).then(|| root.to_string())
            })
        };
        for (id, container) in &self.ws.containers {
            if !self.ws.foreign(id, pkg) {
                continue;
            }
            for import in &container.external_imports {
                if let Some(root) = hazard(import, container) {
                    return Ok(Some(self.glob_reason(&container.path_meta, &root)));
                }
            }
        }
        for sv in self
            .store
            .grep_in_snapshot(self.snapshot_id, "::*", usize::MAX)?
        {
            let Some(container) = self.ws.containers.get(sv.container_id.as_str()) else {
                continue;
            };
            if self.ws.foreign(&sv.container_id, pkg)
                && let Some(root) = hazard(&sv.body, container)
            {
                return Ok(Some(self.glob_reason(&container.path_meta, &root)));
            }
        }
        Ok(None)
    }

    fn glob_reason(&self, path: &str, root: &str) -> String {
        format!(
            "`{path}` glob-imports `{root}::…::*`, which can bring items of library package `{}` \
             into scope without naming them",
            self.shown()
        )
    }

    /// Rule 4: a visited `pub` method called with method syntax by an unvisited foreign symbol.
    fn method_calls(&self, items: &[&SymbolVersion]) -> Result<Option<String>, StoreError> {
        let methods: BTreeSet<&str> = items
            .iter()
            .filter(|sv| sv.parent_id.is_some() && sv.kind == "function")
            .map(|sv| base_name(&sv.display_name))
            .collect();
        if methods.len() > MAX_METHOD_NAMES {
            return Ok(Some(format!(
                "more than {MAX_METHOD_NAMES} visited `pub` methods of library package `{}` to \
                 check for method calls from other crates",
                self.shown()
            )));
        }
        for method in methods {
            for pattern in [format!(".{method}("), format!(".{method}::<")] {
                for sv in self
                    .store
                    .grep_in_snapshot(self.snapshot_id, &pattern, usize::MAX)?
                {
                    if self.ws.foreign(&sv.container_id, self.pkg)
                        && !self.visited.contains(&sv.symbol_id)
                    {
                        return Ok(Some(format!(
                            "`{}` in `{}` calls a method `{method}` that may be the visited `pub` \
                             method of library package `{}` (method calls are not resolved \
                             across crates)",
                            sv.display_name,
                            self.ws.path(&sv.container_id),
                            self.shown()
                        )));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Rule 5: a foreign `ident::…::name` path or `use ident::…::name` the graph did not
    /// resolve to a visited item.
    fn unresolved_paths(
        &self,
        items: &[&SymbolVersion],
        ident: &str,
    ) -> Result<Option<String>, StoreError> {
        let pkg = self.pkg;
        let mut homes_of: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for sv in items {
            homes_of
                .entry(base_name(&sv.display_name))
                .or_default()
                .insert(sv.container_id.as_str());
        }
        // Visited names a `ident::…` path (or use tree) in `text` mentions.
        let mentioned = |text: &str| -> BTreeSet<&str> {
            word_ends(text, ident)
                .filter_map(|end| text[end..].strip_prefix("::"))
                .flat_map(path_words)
                .filter_map(|word| homes_of.get_key_value(word).map(|(name, _)| *name))
                .collect()
        };
        let prefix = format!("{ident}::");
        for sv in self
            .store
            .grep_in_snapshot(self.snapshot_id, &prefix, usize::MAX)?
        {
            if !self.ws.foreign(&sv.container_id, pkg) || self.visited.contains(&sv.symbol_id) {
                continue;
            }
            let names = mentioned(&sv.body);
            if names.is_empty() {
                continue;
            }
            // An unvisited symbol has no edge to a visited item; a mention is still accounted
            // for when it resolved to another item of that name (`Snapshot::new`, not the
            // visited `Commit::new`).
            let targets: BTreeSet<SymbolId> = sv
                .refs
                .iter()
                .filter(|edge| edge.kind != EdgeKind::Unresolved)
                .map(|edge| edge.to.clone())
                .collect();
            let resolved: BTreeSet<String> = self
                .store
                .get_symbols_in_snapshot(self.snapshot_id, &targets)?
                .into_values()
                .map(|target| base_name(&target.display_name).to_string())
                .collect();
            if let Some(name) = names.iter().find(|name| !resolved.contains(**name)) {
                return Ok(Some(format!(
                    "`{}` in `{}` names `{ident}::…::{name}`, but the graph holds no edge from it \
                     to the visited item",
                    sv.display_name,
                    self.ws.path(&sv.container_id)
                )));
            }
        }
        for (id, container) in &self.ws.containers {
            if !self.ws.foreign(id, pkg) {
                continue;
            }
            for import in &container.external_imports {
                if !use_statements(import).any(|tree| use_root(tree) == ident) {
                    continue;
                }
                let unresolved = mentioned(import).into_iter().find(|name| {
                    !container.dep_order.iter().any(|entry| {
                        homes_of
                            .get(name)
                            .is_some_and(|homes| homes.contains(entry.container_id.as_str()))
                    })
                });
                if let Some(name) = unresolved {
                    return Ok(Some(format!(
                        "`{}` imports `{ident}::…::{name}`, but the graph resolved no dependency \
                         on the visited item",
                        container.path_meta
                    )));
                }
            }
        }
        Ok(None)
    }
}

/// Rule 2: a visited macro, trait or trait impl of a package that dependent crate `dependent`
/// (and maybe others) uses.
fn opaque_item(items: &[&SymbolVersion], shown: &str, dependent: &str) -> Option<String> {
    let dependent = if dependent.is_empty() { "." } else { dependent };
    items.iter().find_map(|sv| {
        let what = if sv.kind == "macro" || sv.body.contains("#[proc_macro") {
            "macro (its expansion sites"
        } else if matches!(sv.kind.as_str(), "trait" | "trait_alias") {
            "trait (calls of its methods"
        } else if sv.kind == "impl" && impl_type_names(&sv.display_name).len() == 2 {
            "trait impl (calls of its methods"
        } else {
            return None;
        };
        Some(format!(
            "visited `{}` of library package `{shown}` is a {what} in dependent crates such as \
             `{dependent}` are invisible to the graph)",
            sv.display_name
        ))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packages_follow_cargo_target_layouts() {
        assert_eq!(rust_package("src/lib.rs"), Some(""));
        assert_eq!(rust_package("crates/x/src/a/b.rs"), Some("crates/x/"));
        assert_eq!(rust_package("crates/x/src/tests/t.rs"), Some("crates/x/"));
        assert_eq!(rust_package("crates/x/tests/it/main.rs"), Some("crates/x/"));
        assert_eq!(rust_package("crates/x/benches/b.rs"), Some("crates/x/"));
        assert_eq!(rust_package("crates/x/build.rs"), Some("crates/x/"));
        assert_eq!(rust_package("scripts/tool.rs"), None);
        assert_eq!(rust_src_package("src/lib.rs"), Some(""));
        assert_eq!(rust_src_package("crates/x/src/bin/m.rs"), Some("crates/x/"));
        assert_eq!(rust_src_package("crates/x/tests/t.rs"), None);
        assert_eq!(crate_ident("crates/sace-mcp/").as_deref(), Some("sace_mcp"));
        assert_eq!(crate_ident(""), None);
    }

    #[test]
    fn use_scanning_finds_glob_roots_and_path_words() {
        let text = "pub use ::lib_a::{prelude::*, x};\nuse super::*;\n// a user of `use`\n";
        let trees: Vec<&str> = use_statements(text).collect();
        assert_eq!(use_root(trees[0]), "lib_a");
        assert!(trees[0].contains('*'));
        assert_eq!(use_root(trees[1]), "super");
        assert_eq!(use_root(" {a::*}"), "");
        let words = path_words("gen::{scale, inner::Counter}(1)");
        assert_eq!(
            words.into_iter().collect::<Vec<_>>(),
            ["Counter", "gen", "inner", "scale"]
        );
        let ends: Vec<usize> = word_ends("lib_a::f(); my_lib_a::g()", "lib_a").collect();
        assert_eq!(ends, [5]);
    }
}
