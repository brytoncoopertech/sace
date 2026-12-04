//! Compile-time file inputs of Rust code (`include_str!` / `include_bytes!` / `include!`) for
//! the `validation_referenced_paths` RPC (#188): the polyglot router projects every SACE-tracked
//! target into the validation snapshot, so an asset created or edited only in SACE validates
//! before it is exported to Git.
//!
//! The scanner walks the `syn` AST of each body: comments and string literals are never
//! code, so `// include_str!("x")` or `"include_str!(\"x\")"` is never a target. The token
//! bodies of other macros (`println!`, `cfg_attr`, user macros), which `syn` keeps opaque, are
//! scanned as token trees for nested invocations, and a body `syn` cannot parse at all falls
//! back to its token trees too.

use crate::model::Snapshot;
use crate::model::SnapshotExt as _;
use proc_macro2::{TokenStream, TokenTree};
use std::collections::BTreeSet;
use std::path::Path;
use syn::punctuated::Punctuated;
use syn::visit::{self, Visit};
use syn::{Expr, Lit, LitStr, Macro, Token};

/// The compile-time file-input macros of `std` / `core`.
const INCLUDE_MACROS: [&str; 3] = ["include", "include_str", "include_bytes"];

/// One include macro argument this scanner understands.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Target {
    /// A literal path, relative to the including file's directory.
    File(String),
    /// The suffix of `concat!(env!("CARGO_MANIFEST_DIR"), "<suffix>", ...)`.
    Manifest(String),
}

/// Collects the targets of every include macro reached through the AST of one Rust text.
#[derive(Debug, Default)]
struct Includes {
    found: Vec<Target>,
}

impl<'ast> Visit<'ast> for Includes {
    fn visit_macro(&mut self, mac: &'ast Macro) {
        self.invocation(&mac.path, &mac.tokens);
    }

    /// `#[cfg_attr(docsrs, doc = include_str!("../README.md"))]`: list attributes keep their
    /// arguments as tokens.
    fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
        if let syn::Meta::List(list) = &attr.meta {
            self.tokens(list.tokens.clone());
        }
        visit::visit_attribute(self, attr);
    }
}

impl Includes {
    /// One macro invocation `path!(tokens)`: an include records its target; any other macro's
    /// body is searched for nested invocations.
    fn invocation(&mut self, path: &syn::Path, tokens: &TokenStream) {
        if macro_name(path).is_some_and(|name| INCLUDE_MACROS.contains(&name.as_str())) {
            let argument = syn::parse::Parser::parse2(
                Punctuated::<Expr, Token![,]>::parse_terminated,
                tokens.clone(),
            );
            if let Ok(argument) = argument
                && let [path] = argument.iter().collect::<Vec<_>>().as_slice()
                && let Some(target) = target(path)
            {
                self.found.push(target);
            }
            return;
        }
        self.tokens(tokens.clone());
    }

    /// Every `name!(...)` / `name![...]` / `name!{...}` invocation in raw tokens (a macro body
    /// or a text `syn` cannot parse as a file), at any depth.
    fn tokens(&mut self, tokens: TokenStream) {
        let trees: Vec<TokenTree> = tokens.into_iter().collect();
        for (index, tree) in trees.iter().enumerate() {
            match tree {
                TokenTree::Group(group) => {
                    let before = index
                        .checked_sub(2)
                        .and_then(|start| trees.get(start..index));
                    if let Some([TokenTree::Ident(name), TokenTree::Punct(bang)]) = before
                        && bang.as_char() == '!'
                    {
                        self.invocation(&syn::Path::from(name.clone()), &group.stream());
                    } else {
                        self.tokens(group.stream());
                    }
                }
                TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
            }
        }
    }
}

/// The macro a path names (its last segment: `std::include_str` is `include_str`).
fn macro_name(path: &syn::Path) -> Option<String> {
    let last = path.segments.last()?;
    last.arguments.is_none().then(|| last.ident.to_string())
}

/// The target an include macro's argument names: a string literal, or a `concat!` of string
/// literals optionally led by `env!("CARGO_MANIFEST_DIR")` (nested `concat!`s included).
/// Anything else (e.g. `env!("OUT_DIR")`, a `const`) names no file SACE tracks.
fn target(expr: &Expr) -> Option<Target> {
    match expr {
        Expr::Lit(syn::ExprLit {
            lit: Lit::Str(path),
            ..
        }) => Some(Target::File(path.value())),
        Expr::Group(group) => target(&group.expr),
        Expr::Paren(paren) => target(&paren.expr),
        Expr::Macro(mac) if macro_name(&mac.mac.path).as_deref() == Some("concat") => {
            concat(&mac.mac)
        }
        _ => None,
    }
}

/// `concat!(...)` of string literals, optionally led by `env!("CARGO_MANIFEST_DIR")`.
fn concat(mac: &Macro) -> Option<Target> {
    let parts = mac
        .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
        .ok()?;
    let mut manifest = false;
    let mut text = String::new();
    for (index, part) in parts.iter().enumerate() {
        match part {
            Expr::Macro(env)
                if index == 0 && macro_name(&env.mac.path).as_deref() == Some("env") =>
            {
                let name = env
                    .mac
                    .parse_body_with(Punctuated::<LitStr, Token![,]>::parse_terminated)
                    .ok()?;
                if name.len() != 1 || name.first()?.value() != "CARGO_MANIFEST_DIR" {
                    return None;
                }
                manifest = true;
            }
            other => match target(other)? {
                Target::File(piece) => text.push_str(&piece),
                Target::Manifest(_) => return None,
            },
        }
    }
    Some(if manifest {
        Target::Manifest(text)
    } else {
        Target::File(text)
    })
}

/// Every include macro target in Rust `text` (one item, or a file header): through its `syn`
/// AST when it parses as a file, otherwise through its token trees. Text that does not even
/// lex (an unterminated literal) names no target: it cannot compile anyway.
fn include_targets(text: &str) -> Vec<Target> {
    let mut includes = Includes::default();
    match syn::parse_file(text) {
        Ok(file) => includes.visit_file(&file),
        Err(_) => {
            if let Ok(tokens) = text.parse::<TokenStream>() {
                includes.tokens(tokens);
            }
        }
    }
    includes.found
}

/// `base/rel`, normalized (`.` dropped, `..` pops one component). `None` when `rel` is absolute
/// or the result escapes the repository root: such a target is never resolved.
fn resolve(base: &str, rel: &str) -> Option<String> {
    let rel = rel.replace('\\', "/");
    if rel.starts_with('/') || rel.as_bytes().get(1) == Some(&b':') {
        return None;
    }
    let mut parts: Vec<&str> = Vec::new();
    for part in base.split('/').chain(rel.split('/')) {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            other => parts.push(other),
        }
    }
    (!parts.is_empty()).then(|| parts.join("/"))
}

/// The package directory (`CARGO_MANIFEST_DIR`, repo-relative) of a file in `dir`: the nearest
/// ancestor, `dir` included, whose `Cargo.toml` the snapshot or the checkout at `repo_root` holds.
fn package_dir(dir: &str, manifests: &BTreeSet<&str>, repo_root: Option<&Path>) -> Option<String> {
    let mut cur = Some(dir);
    while let Some(d) = cur {
        let manifest = if d.is_empty() {
            "Cargo.toml".to_string()
        } else {
            format!("{d}/Cargo.toml")
        };
        if manifests.contains(manifest.as_str())
            || repo_root.is_some_and(|root| root.join(&manifest).is_file())
        {
            return Some(d.to_string());
        }
        cur = (!d.is_empty()).then(|| d.rsplit_once('/').map_or("", |(parent, _)| parent));
    }
    None
}

/// Whether `path` is a plain repo-relative path (no absolute prefix, drive, empty, `.` or `..`
/// component) that may be written into a scratch mirror.
pub(crate) fn is_safe_relative(path: &str) -> bool {
    !path.starts_with('/')
        && path
            .split('/')
            .all(|part| !matches!(part, "" | "." | "..") && !part.contains(':'))
}

/// Repo-relative targets of every include macro in the live Rust code of `snap`: symbol bodies
/// and container headers (a crate's `#![doc = include_str!("../README.md")]`). All of `snap` is
/// scanned, not only the symbols under check, because the whole crate is compiled. Literal paths
/// resolve against the including file's directory, `concat!(env!("CARGO_MANIFEST_DIR"), "/..")`
/// against its package directory; absolute targets and targets escaping the repository root are
/// dropped.
pub(crate) fn referenced_paths(snap: &Snapshot, repo_root: Option<&Path>) -> BTreeSet<String> {
    let manifests: BTreeSet<&str> = snap
        .containers
        .values()
        .map(|c| c.path_meta.as_str())
        .filter(|p| p.rsplit('/').next() == Some("Cargo.toml"))
        .collect();
    let by_container = snap.symbols_by_container();
    let mut out = BTreeSet::new();
    for c in snap.containers.values().filter(|c| c.language == "rust") {
        let file = c.path_meta.replace('\\', "/");
        let dir = file.rsplit_once('/').map_or("", |(d, _)| d);
        let bodies = by_container
            .get(c.container_id.as_str())
            .into_iter()
            .flatten()
            .map(|sv| sv.body.as_str());
        // The header lines parse together: one attribute may span several of them.
        let header = c.external_imports.join("\n");
        for text in std::iter::once(header.as_str()).chain(bodies) {
            for target in include_targets(text) {
                let resolved = match target {
                    Target::File(rel) => resolve(dir, &rel),
                    Target::Manifest(suffix) => suffix
                        .strip_prefix(['/', '\\'])
                        .and_then(|rel| resolve(&package_dir(dir, &manifests, repo_root)?, rel)),
                };
                out.extend(resolved);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn snapshot(files: &[(&str, &str)]) -> Snapshot {
        let list: Vec<(String, String)> = files
            .iter()
            .map(|(p, t)| ((*p).to_string(), (*t).to_string()))
            .collect();
        crate::import::build_snapshot(&list)
    }

    fn set(paths: &[&str]) -> BTreeSet<String> {
        paths.iter().map(|p| (*p).to_string()).collect()
    }

    #[test]
    fn include_targets_resolve_against_the_file_and_the_package_dir() {
        let mut snap = snapshot(&[
            (
                "crates/a/src/lib.rs",
                "#![doc = include_str!(\"../README.md\")]\n\npub const B: &str = include_str!(\"../assets/banner.txt\");\npub const I: &[u8] = include_bytes!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/assets/info.txt\"));\npub const R: &str = include_str!(r#\"raw/../data.json\"#);\npub const O: &str = include_str!(concat!(env!(\"OUT_DIR\"), \"/gen.rs\"));\npub const E: &str = include_str!(\"../../../../outside.txt\");\npub const A: &str = include_str!(\"/etc/passwd\");\npub const N: &str = my_include_str!(\"not/a/target.txt\");\n",
            ),
            ("crates/a/src/gen.rs", "include!(\"parts/one.rs\");\n"),
        ]);
        let want_without_manifest = set(&[
            "crates/a/README.md",
            "crates/a/assets/banner.txt",
            "crates/a/src/data.json",
            "crates/a/src/parts/one.rs",
        ]);
        assert_eq!(
            referenced_paths(&snap, None),
            want_without_manifest,
            "`CARGO_MANIFEST_DIR` is never guessed; `..` past the root and absolute paths are dropped"
        );
        let Some(mut manifest) = snap.containers.values().next().cloned() else {
            panic!("the fixture has containers");
        };
        manifest.container_id = "ctr_manifest".into();
        manifest.path_meta = "crates/a/Cargo.toml".into();
        manifest.language = "config".into();
        manifest.members.clear();
        manifest.external_imports.clear();
        snap.containers
            .insert(manifest.container_id.clone(), manifest);
        let mut want = want_without_manifest;
        want.insert("crates/a/assets/info.txt".into());
        assert_eq!(referenced_paths(&snap, None), want);
    }

    fn targets(text: &str) -> Vec<Target> {
        include_targets(text)
    }

    fn file(path: &str) -> Target {
        Target::File(path.into())
    }

    /// #191: comments, doc comments and string / raw-string / byte-string literals that merely
    /// spell an include macro are never targets, nor is a macro whose name only ends in one.
    #[test]
    fn hostile_text_that_only_spells_an_include_is_ignored() {
        let text = concat!(
            "// include_str!(\"fake/line.txt\")\n",
            "/* include_bytes!(\"fake/block.bin\") /* nested include!(\"fake/n.rs\") */ */\n",
            "/// include_str!(\"fake/outer_doc.md\")\n",
            "pub fn f() -> usize {\n",
            "    //! include_str!(\"fake/inner_doc.md\")\n",
            "    let a = \"include_str!(\\\"fake/string.txt\\\")\";\n",
            "    let b = r#\"include!(\"fake/raw.rs\")\"#;\n",
            "    let c = b\"include_bytes!(fake/bytes.bin)\";\n",
            "    let d = my_include_str!(\"fake/glued.txt\");\n",
            "    let e = 'i';\n",
            "    a.len() + b.len() + c.len() + d.len() + usize::from(e == 'x')\n",
            "}\n",
        );
        assert!(syn::parse_file(text).is_ok(), "the fixture is valid Rust");
        assert_eq!(targets(text), [], "{text}");
        // The same hostile text inside a body syn cannot parse goes through its token trees,
        // which also never contain comments or literal contents.
        let broken = format!("{text}\nfn broken() {{ let = ; }}");
        assert!(syn::parse_file(&broken).is_err());
        assert!(broken.parse::<TokenStream>().is_ok(), "it still lexes");
        assert_eq!(targets(&broken), []);
    }

    /// Every argument shape `rustc` accepts that names a tracked file, at any nesting: macro
    /// bodies syn keeps opaque, `cfg_attr` attributes, item-level `include!`, paths, brace
    /// delimiters, trailing commas and nested `concat!`s.
    #[test]
    fn include_arguments_resolve_through_the_ast_at_any_depth() {
        let text = concat!(
            "#![cfg_attr(docsrs, doc = include_str!(\"../DOCS.md\"))]\n",
            "include!(\"generated/items.rs\");\n",
            "pub fn f() {\n",
            "    println!(\"{}\", include_str!(\"in/println.txt\"));\n",
            "    let _ = vec![include_bytes!(\"in/vec.bin\").len()];\n",
            "    let _ = std::include_str!(\"in/path.txt\");\n",
            "    let _ = ::core::include_bytes! { \"in/brace.bin\" };\n",
            "    let _ = include_str!(\"in/trailing.txt\",);\n",
            "    let _ = include_str!(concat!(\"in/\", \"concat.txt\"));\n",
            "    let _ = include_str!(concat!(\"in/\", concat!(\"deep/\", \"er.txt\")));\n",
            "    let _ = include_bytes!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/\", \"assets/m.bin\"));\n",
            "    let _ = include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\",), \"/assets/t.txt\",));\n",
            "    let _ = include_str!(concat!(env!(\"OUT_DIR\"), \"/gen.txt\"));\n",
            "    let _ = include_str!(PATH);\n",
            "    let _ = include_str!(\"a.txt\", \"b.txt\");\n",
            "    let _ = include_str!(concat!(\"x\", env!(\"CARGO_MANIFEST_DIR\")));\n",
            "}\n",
            "macro_rules! embed { ($p:literal) => { include_str!($p) }; }\n",
        );
        assert_eq!(
            targets(text),
            [
                file("../DOCS.md"),
                file("generated/items.rs"),
                file("in/println.txt"),
                file("in/vec.bin"),
                file("in/path.txt"),
                file("in/brace.bin"),
                file("in/trailing.txt"),
                file("in/concat.txt"),
                file("in/deep/er.txt"),
                Target::Manifest("/assets/m.bin".into()),
                Target::Manifest("/assets/t.txt".into()),
            ]
        );
        let unparsable =
            "fn broken() { let = ; println!(\"{}\", include_str!(\"in/broken.txt\")); }";
        assert_eq!(targets(unparsable), [file("in/broken.txt")]);
        assert_eq!(
            targets("let s = \"unterminated"),
            [],
            "text that does not lex"
        );
    }

    /// A header attribute split over several `external_imports` lines still parses as one.
    #[test]
    fn a_multi_line_header_attribute_is_one_target() {
        let mut snap = snapshot(&[("crates/a/src/lib.rs", "pub fn f() {}\n")]);
        let Some(container) = snap.containers.values_mut().next() else {
            panic!("the fixture has a container");
        };
        container.external_imports = vec![
            "//! Crate docs mention include_str!(\"fake/doc.md\") in prose.".into(),
            "#![doc = include_str!(".into(),
            "    \"../README.md\"".into(),
            ")]".into(),
        ];
        assert_eq!(referenced_paths(&snap, None), set(&["crates/a/README.md"]));
    }

    #[test]
    fn only_plain_relative_paths_are_safe() {
        assert!(is_safe_relative("crates/a/assets/x.txt"));
        for bad in ["/etc/passwd", "a/../b", "./a", "a//b", "C:/x", ""] {
            assert!(!is_safe_relative(bad), "{bad}");
        }
    }
}
