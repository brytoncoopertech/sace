//! `import_repo` / `import_files`: walk `.rs` files, extract symbols, resolve refs, hash.

use crate::check::MetaCache;
use crate::extract::{ImplMember, RawFile, extract_file, sanitize, surface_for};
use crate::model::{Container, Contract, Snapshot, SymbolVersion, sha256_hex};
use crate::resolve::CrateIndex;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

pub(crate) const LANGUAGE: &str = "rust";

/// Whether `path` names a Rust source file. Exactly `.rs`: Cargo and rustc never treat
/// `.RS` (or any other spelling) as a Rust module, so the comparison is deliberately
/// case-sensitive.
#[expect(
    clippy::case_sensitive_file_extension_comparisons,
    reason = "Cargo and rustc only load lowercase `.rs` files as Rust modules"
)]
pub(crate) fn is_rs_path(path: &str) -> bool {
    path.ends_with(".rs")
}

/// Directory names skipped when they are NOT known to git: build output and vendored trees.
/// `target` is only skipped when it really is Cargo build output ([`is_build_output_dir`]), so a
/// source module directory such as `src/input/target/` is still imported.
const DEFAULT_SKIP_DIRS: &[&str] = &[
    "target",
    "node_modules",
    "dist",
    "cdk.out",
    "coverage",
    "__pycache__",
];

/// `SACE_EXCLUDE`: comma-separated directory names the user excludes everywhere, tracked or not.
fn user_excluded_dirs() -> BTreeSet<String> {
    std::env::var("SACE_EXCLUDE")
        .unwrap_or_default()
        .split(',')
        .map(str::trim)
        .filter(|e| !e.is_empty())
        .map(String::from)
        .collect()
}

/// Is `dir` (a directory named `target`, or any directory) Cargo build output rather than source?
/// Cargo writes `CACHEDIR.TAG` and `.rustc_info.json` into every target dir it creates; `debug/`
/// / `release/` profiles and a sibling `Cargo.toml` identify older or partial ones.
pub(crate) fn is_build_output_dir(dir: &Path) -> bool {
    dir.join("CACHEDIR.TAG").is_file()
        || dir.join(".rustc_info.json").is_file()
        || dir.join("debug").is_dir()
        || dir.join("release").is_dir()
        || dir.parent().is_some_and(|p| p.join("Cargo.toml").is_file())
}

/// Should a directory found by a filesystem walk (no git information) be skipped? Dot-dirs,
/// `SACE_EXCLUDE`, the default skip names, and `target` only when it is build output.
pub(crate) fn skip_walked_dir(dir: &Path, name: &str, user: &BTreeSet<String>) -> bool {
    if name.starts_with('.') || user.contains(name) {
        return true;
    }
    if name == "target" {
        return is_build_output_dir(dir);
    }
    DEFAULT_SKIP_DIRS.contains(&name)
}

/// `SACE_RESPECT_GITIGNORE` (default ON; `0` / `false` / `no` / `off` disable it).
fn respect_gitignore() -> bool {
    !matches!(
        std::env::var("SACE_RESPECT_GITIGNORE")
            .unwrap_or_default()
            .trim()
            .to_ascii_lowercase()
            .as_str(),
        "0" | "false" | "no" | "off"
    )
}

/// What git knows under `root`, as `root`-relative `/` paths.
#[derive(Debug, Default)]
pub(crate) struct GitFiles {
    /// `git ls-files --cached`: tracked (including tracked files a `.gitignore` re-includes or
    /// that were force-added under an ignored directory such as `**/target/`). May list files
    /// deleted from the working tree.
    pub tracked: BTreeSet<String>,
    /// `git ls-files --others --exclude-standard`: untracked and not ignored.
    pub untracked: BTreeSet<String>,
}

/// [`GitFiles`] of `root`, or `None` when `root` is not in a git worktree, git fails, gitignore
/// support is off, or git lists nothing (e.g. `root` itself is ignored by an enclosing repo).
pub(crate) fn git_files(root: &Path) -> Option<GitFiles> {
    if !respect_gitignore() {
        return None;
    }
    let ls = |args: &[&str]| {
        sace_host::git_ls_files(root, args, sace_host::DEFAULT_GIT_TIMEOUT).map(|l| l.paths)
    };
    let tracked = ls(&["--cached"])?;
    let untracked = ls(&["--others", "--exclude-standard"])?;
    if tracked.is_empty() && untracked.is_empty() {
        return None;
    }
    Some(GitFiles { tracked, untracked })
}

/// Should an UNTRACKED (but not ignored) `rel` path be skipped by the default name rules? Git
/// has not ignored it, but a repo without a `target/` ignore rule would otherwise flood us with
/// build output.
pub(crate) fn untracked_in_skipped_dir(root: &Path, rel: &str) -> bool {
    let parts: Vec<&str> = rel.split('/').collect();
    let Some((_, dirs)) = parts.split_last() else {
        return true;
    };
    let mut cur = root.to_path_buf();
    for d in dirs {
        cur.push(d);
        if *d == "target" {
            if is_build_output_dir(&cur) {
                return true;
            }
        } else if DEFAULT_SKIP_DIRS.contains(d) {
            return true;
        }
    }
    false
}

/// Sorted repo-relative (`/`-separated) paths of every `.rs` file under `root`.
///
/// Inside a git worktree the list comes from git, which has already applied every `.gitignore`
/// (including `!…/target/…` re-includes): tracked files are always kept (only dot-dirs and
/// `SACE_EXCLUDE` apply), untracked-but-not-ignored files additionally skip the default build /
/// vendor directories. Outside git, a recursive walk skips dot-dirs, `SACE_EXCLUDE`, the default
/// names, and `target/` directories that are Cargo build output.
pub(crate) fn walk_rs_files(root: &Path) -> Result<Vec<String>, String> {
    let user = user_excluded_dirs();
    if let Some(git) = git_files(root) {
        let safe = sace_host::WorkspaceDiscovery::new(root);
        let keep = |rel: &String, tracked: bool| {
            let parts: Vec<&str> = rel.split('/').collect();
            let Some((file, dirs)) = parts.split_last() else {
                return false;
            };
            is_rs_path(file)
                && !dirs.iter().any(|d| d.starts_with('.') || user.contains(*d))
                && (tracked || !untracked_in_skipped_dir(root, rel))
                // `--cached` also lists files deleted from the working tree; symlinks and files
                // inside nested repositories are refused.
                && safe.check_path(rel).is_ok()
        };
        let mut out: BTreeSet<String> = git
            .tracked
            .iter()
            .filter(|rel| keep(rel, true))
            .cloned()
            .collect();
        out.extend(git.untracked.iter().filter(|rel| keep(rel, false)).cloned());
        return Ok(out.into_iter().collect());
    }
    sace_host::WorkspaceDiscovery::new(root)
        .select(is_rs_path)
        .git(false)
        .root_gitignore(false)
        .skip_dir_if(|dir, rel| skip_walked_dir(dir, rel.rsplit('/').next().unwrap_or(rel), &user))
        .discover()
        .map(|listing| listing.paths)
}

fn unique_id(taken: &mut BTreeSet<String>, candidates: &[String], salt: &str) -> String {
    for c in candidates {
        if taken.insert(c.clone()) {
            return c.clone();
        }
    }
    let mut n = 0u32;
    loop {
        let c = format!(
            "{}_{}",
            candidates[0],
            &sha256_hex(format!("{salt}#{n}").as_bytes())[..8]
        );
        if taken.insert(c.clone()) {
            return c;
        }
        n += 1;
    }
}

/// Build a full snapshot from in-memory `(path_meta, source)` files.
#[cfg(test)]
pub(crate) fn build_snapshot(files: &[(String, String)]) -> Snapshot {
    build_snapshot_in(files, None)
}

pub(crate) fn read_files(root: &Path, rels: &[String]) -> Result<Vec<(String, String)>, String> {
    rels.iter()
        .map(|rel| {
            let p = root.join(rel);
            let bytes = fs::read(&p).map_err(|e| format!("read {}: {e}", p.display()))?;
            let src = String::from_utf8(bytes).map_err(|_| format!("{rel}: not valid UTF-8"))?;
            Ok((rel.clone(), src))
        })
        .collect()
}

#[cfg(test)]
pub(crate) fn import_repo(root: &Path) -> Result<Snapshot, String> {
    import_repo_cached(root, &mut MetaCache::default())
}

/// [`import_repo`] reusing the sidecar's `cargo metadata` cache.
pub(crate) fn import_repo_cached(root: &Path, state: &mut MetaCache) -> Result<Snapshot, String> {
    let rels = walk_rs_files(root)?;
    Ok(build_snapshot_scoped(
        &read_files(root, &rels)?,
        Some(root),
        None,
        state,
    ))
}

/// Incremental import for `sync_from_git`: exactly [`import_repo`] restricted to the containers
/// of `wanted` (ids, refs, `dep_order` and hashes included).
#[cfg(test)]
pub(crate) fn import_files(root: &Path, wanted: &[String]) -> Result<Snapshot, String> {
    import_files_cached(root, wanted, &mut MetaCache::default())
}

/// [`import_files`] reusing the sidecar's `cargo metadata` cache.
///
/// Ids are derived from paths and names in walk order (a colliding slug takes a hashed suffix),
/// and refs resolve against every crate on disk (an `impl` in any crate can add associated
/// items to a type), so every walked file is still extracted, in parallel. Only the per-symbol
/// work whose result the caller would drop is skipped: refs, `dep_order` and hashes of the
/// containers outside `wanted`.
pub(crate) fn import_files_cached(
    root: &Path,
    wanted: &[String],
    state: &mut MetaCache,
) -> Result<Snapshot, String> {
    let wanted: BTreeSet<String> = wanted
        .iter()
        .map(|p| p.trim_start_matches("./").replace('\\', "/"))
        .collect();
    let rels = walk_rs_files(root)?;
    Ok(build_snapshot_scoped(
        &read_files(root, &rels)?,
        Some(root),
        Some(&wanted),
        state,
    ))
}

/// Split an `impl` into its own text and one child symbol per associated item.
///
/// The parent body keeps only its own source: every child's byte range is cut out and nothing is
/// left in its place. Each child's `order_rank` is its structural slot
/// ([`sace_host::cut_children`]): which gap between the impl's own items it sat in (counted from
/// the closing brace), its line distance to the end of that gap and its column, so projection
/// puts it back byte-exactly. An impl whose children cannot be encoded stays ONE symbol.
fn impl_children(
    parent: &mut SymbolVersion,
    taken: &mut BTreeSet<String>,
    split: ImplSplit,
) -> Vec<SymbolVersion> {
    let ImplSplit {
        members: extracted,
        cut,
        reduced_surface,
    } = split;
    let mut names = BTreeMap::new();
    let mut children = Vec::with_capacity(extracted.len());
    for (member, rank) in extracted.into_iter().zip(cut.ranks) {
        let info = member.info;
        let count = names
            .entry((info.namespace, info.name.clone()))
            .or_insert(0);
        let name = if *count == 0 {
            info.name
        } else {
            format!("{}#{}", info.name, count)
        };
        *count += 1;
        let slug = sanitize(&name.replace('#', "_"));
        let id = unique_id(
            taken,
            &[
                format!("{}__{slug}", parent.symbol_id),
                format!("{}__{}_{slug}", parent.symbol_id, info.namespace),
            ],
            &format!("{}:{}:{name}", parent.symbol_id, info.namespace),
        );
        let mut child = parent.clone();
        child.symbol_id = id;
        child.parent_id = Some(parent.symbol_id.clone());
        child.kind = info.kind.into();
        child.namespace = info.namespace.into();
        child.display_name = name;
        child.visibility = info.visibility;
        child.body = parent.body[member.range].to_string();
        child.doc = member.doc;
        child.contract = Contract::new(LANGUAGE, &member.surface);
        child.order_rank = rank;
        children.push(child);
    }
    parent.body = cut.reduced;
    parent.contract = Contract::new(LANGUAGE, &reduced_surface);
    children
}

/// An `impl`'s associated items cut out of its text (see [`impl_children`]): everything that
/// needs `syn`, computed before ids are assigned.
struct ImplSplit {
    members: Vec<ImplMember>,
    cut: sace_host::Cut,
    /// Contract surface of the reduced parent text.
    reduced_surface: String,
}

fn split_impl(body: &str) -> Option<ImplSplit> {
    let members = crate::extract::extract_impl_members(body);
    if members.is_empty() {
        return None;
    }
    let layout = crate::extract::impl_member_layout(body)?;
    let ranges: Vec<_> = members.iter().map(|member| member.range.clone()).collect();
    let cut = sace_host::cut_children(body, &layout, &ranges)?;
    let reduced_surface = surface_for(&cut.reduced);
    Some(ImplSplit {
        members,
        cut,
        reduced_surface,
    })
}

/// One file's parse: its items plus, per item, the contract surface and the `impl` split.
struct ParsedFile {
    raw: RawFile,
    items: Vec<(String, Option<ImplSplit>)>,
}

fn parse_file(src: &str) -> ParsedFile {
    let raw = extract_file(src);
    let items = raw
        .items
        .iter()
        .map(|it| {
            let split = if it.kind == "impl" {
                split_impl(&it.text)
            } else {
                None
            };
            (surface_for(&it.text), split)
        })
        .collect();
    ParsedFile { raw, items }
}

/// Parse workers never exceed this many threads.
const MAX_PARSE_WORKERS: usize = 16;
/// A worker is only worth starting for at least this many files.
const FILES_PER_PARSE_WORKER: usize = 8;
/// Deeply nested items recurse deeply in `syn`: give workers more stack than a default thread.
const PARSE_WORKER_STACK: usize = 64 << 20;

/// [`parse_file`] of every file, in order. Parsing is pure and dominates an import, so it runs on
/// scoped worker threads; a file a worker did not deliver (spawn failure, panic) is parsed on the
/// calling thread, so the result never depends on the thread count.
fn parse_files(files: &[(String, String)]) -> Vec<ParsedFile> {
    let workers = std::thread::available_parallelism()
        .map_or(1, std::num::NonZeroUsize::get)
        .min(MAX_PARSE_WORKERS)
        .min(files.len() / FILES_PER_PARSE_WORKER);
    let mut parsed: Vec<Option<ParsedFile>> = Vec::new();
    parsed.resize_with(files.len(), || None);
    if workers > 1 {
        // Largest first, so one big file never starts last and leaves the other workers idle.
        let mut order: Vec<usize> = (0..files.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(files[i].1.len()));
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..workers)
                .filter_map(|n| {
                    std::thread::Builder::new()
                        .name(format!("sace-rs-parse-{n}"))
                        .stack_size(PARSE_WORKER_STACK)
                        .spawn_scoped(scope, || {
                            let mut out = Vec::new();
                            while let Some(&i) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                                out.push((i, parse_file(&files[i].1)));
                            }
                            out
                        })
                        .ok()
                })
                .collect();
            for handle in handles {
                for (i, file) in handle.join().unwrap_or_default() {
                    parsed[i] = Some(file);
                }
            }
        });
    }
    parsed
        .into_iter()
        .zip(files)
        .map(|(file, (_, src))| file.unwrap_or_else(|| parse_file(src)))
        .collect()
}

/// [`build_snapshot`] with the import root, whose `Cargo.toml`s name the library crates that
/// integration tests, examples, benches and binaries refer to (see `CrateIndex::build_in`).
/// `parse_in_memory`: exactly the snapshot [`import_files`] yields for a checkout holding ONLY
/// `rel` with `src` (the scratch root `write_file` would otherwise materialize), without touching
/// the filesystem. Such a checkout has no `Cargo.toml` workspace and no git, so refs resolve
/// within the file ([`build_snapshot_in`] with no root) and the non-git walk filters apply: a
/// non-`.rs` path, or one under a dot-dir, a `SACE_EXCLUDE` dir or a default skip dir, imports
/// nothing (a lone scratch `target/` is not Cargo build output, so it is still imported).
pub(crate) fn parse_in_memory(rel: &str, src: &str) -> Snapshot {
    let rel = rel.trim_start_matches("./").replace('\\', "/");
    let user = user_excluded_dirs();
    let parts: Vec<&str> = rel.split('/').collect();
    let walked = parts.split_last().is_some_and(|(file, dirs)| {
        is_rs_path(file)
            && !dirs.iter().any(|d| {
                d.is_empty()
                    || d.starts_with('.')
                    || user.contains(*d)
                    || (*d != "target" && DEFAULT_SKIP_DIRS.contains(d))
            })
    });
    if !walked {
        let mut empty = Snapshot {
            snapshot_id: String::new(),
            symbols: BTreeMap::new(),
            containers: BTreeMap::new(),
        };
        empty.compute_id();
        return empty;
    }
    build_snapshot_in(&[(rel, src.to_string())], None)
}

pub(crate) fn build_snapshot_in(files: &[(String, String)], root: Option<&Path>) -> Snapshot {
    build_snapshot_scoped(files, root, None, &mut MetaCache::default())
}

/// [`build_snapshot_in`] keeping only the containers whose path is in `keep` (all when `None`).
/// Ids and the name index always cover every file; refs, `dep_order` and hashes are computed
/// only for what is kept, which equals the full snapshot restricted to `keep`.
fn build_snapshot_scoped(
    files: &[(String, String)],
    root: Option<&Path>,
    keep: Option<&BTreeSet<String>>,
    state: &mut MetaCache,
) -> Snapshot {
    let mut symbols = BTreeMap::new();
    let mut containers = BTreeMap::new();
    let mut taken_ctr = BTreeSet::new();
    let mut taken_sym = BTreeSet::new();

    for ((rel, _), parsed) in files.iter().zip(parse_files(files)) {
        let ParsedFile { raw, items } = parsed;
        if let Some(err) = &raw.parse_error {
            eprintln!(
                "[sace-adapter-rs] {rel}: not parseable by syn ({err}); imported as one verbatim symbol"
            );
        }
        let stem = rel.strip_suffix(".rs").unwrap_or(rel);
        let fslug = sanitize(stem);
        let cid = unique_id(&mut taken_ctr, &[format!("ctr_{fslug}")], rel);
        let mut name_counts: BTreeMap<(String, String), usize> = BTreeMap::new();
        let mut members = Vec::new();
        let mut ordering_sensitive = false;
        for (it, (surface, split)) in raw.items.iter().zip(items) {
            let n = name_counts
                .entry((it.namespace.clone(), it.name.clone()))
                .or_insert(0);
            let display = if *n == 0 {
                it.name.clone()
            } else {
                format!("{}#{}", it.name, n)
            };
            *n += 1;
            let dslug = sanitize(&display.replace('#', "_"));
            let sid = unique_id(
                &mut taken_sym,
                &[
                    format!("sym_{fslug}__{dslug}"),
                    format!("sym_{fslug}__{}_{dslug}", it.namespace),
                ],
                &format!("{rel}:{}:{display}", it.namespace),
            );
            if it.kind == "macro" {
                ordering_sensitive = true;
            }
            let mut sv = SymbolVersion {
                symbol_id: sid.clone(),
                alive: true,
                language: LANGUAGE.into(),
                kind: it.kind.clone(),
                display_name: display,
                namespace: it.namespace.clone(),
                container_id: cid.clone(),
                parent_id: None,
                visibility: it.visibility.clone(),
                body: it.text.clone(),
                doc: it.doc.clone(),
                contract: Contract::new(LANGUAGE, &surface),
                refs: BTreeSet::new(),
                order_rank: it.order_rank,
                body_hash: String::new(),
                version_hash: String::new(),
                body_commit: String::new(),
                meta_commit: String::new(),
                last_commit: String::new(),
                sym_ver: 0,
                source_line: None,
            };
            members.push(sid.clone());
            if let Some(split) = split {
                for child in impl_children(&mut sv, &mut taken_sym, split) {
                    members.push(child.symbol_id.clone());
                    symbols.insert(child.symbol_id.clone(), child);
                }
            }
            symbols.insert(sid, sv);
        }
        let file_name = rel.rsplit('/').next().unwrap_or(rel);
        let kind = if matches!(file_name, "lib.rs" | "main.rs") {
            "crate_root"
        } else {
            "module"
        };
        containers.insert(
            cid.clone(),
            Container {
                container_id: cid,
                language: LANGUAGE.into(),
                kind: kind.into(),
                path_meta: rel.clone(),
                members,
                dep_order: Vec::new(),
                external_imports: raw.external_imports,
                ordering_sensitive,
                order_ver: 0,
                container_hash: String::new(),
            },
        );
    }

    let mut snap = Snapshot {
        snapshot_id: String::new(),
        symbols,
        containers,
    };
    let idx = CrateIndex::build_cached(&snap, root, state);
    let kept: BTreeSet<String> = snap
        .containers
        .values()
        .filter(|c| keep.is_none_or(|keep| keep.contains(&c.path_meta)))
        .map(|c| c.container_id.clone())
        .collect();
    let refs: BTreeMap<String, _> = snap
        .symbols
        .values()
        .filter(|sv| kept.contains(&sv.container_id))
        .map(|sv| (sv.symbol_id.clone(), idx.refs_for(sv).0))
        .collect();
    let deps: BTreeMap<String, _> = kept
        .iter()
        .map(|cid| (cid.clone(), idx.dep_order(&snap, cid)))
        .collect();
    drop(idx);
    snap.containers.retain(|cid, _| kept.contains(cid));
    snap.symbols.retain(|_, sv| kept.contains(&sv.container_id));
    for (sid, edges) in refs {
        if let Some(sv) = snap.symbols.get_mut(&sid) {
            sv.refs = edges.into_iter().collect();
            sv.rehash();
        }
    }
    for (cid, d) in deps {
        if let Some(c) = snap.containers.get_mut(&cid) {
            c.dep_order = d;
            c.rehash();
        }
    }
    snap.compute_id();
    snap
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("sace-rs-walk-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn write(root: &Path, rel: &str, text: &str) {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, text).unwrap();
    }

    /// #279: the in-memory parse is byte-identical to `import_files` over a scratch checkout
    /// holding only that file, and applies the same walk filters.
    #[test]
    fn parse_in_memory_matches_a_single_file_scratch_import() {
        let src = "use std::fmt;\n\npub struct Money(i64);\n\nimpl fmt::Display for Money {\n    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {\n        write!(f, \"{}\", self.0)\n    }\n}\n\npub fn total(a: Money) -> Money {\n    a\n}\n";
        for rel in ["src/lib.rs", "src/target/mod.rs", "crates/x/src/money.rs"] {
            let root = scratch(&format!("in-memory-{}", rel.replace('/', "_")));
            write(&root, rel, src);
            let disk = import_files(&root, &[rel.to_string()]).unwrap();
            let _ = fs::remove_dir_all(&root);
            let memory = parse_in_memory(rel, src);
            assert_eq!(memory, disk, "{rel}");
            assert_eq!(memory.containers.len(), 1, "{rel}");
        }
        for rel in ["src/lib.txt", ".hidden/lib.rs", "node_modules/x/lib.rs"] {
            let memory = parse_in_memory(rel, src);
            assert!(memory.containers.is_empty(), "{rel}");
            assert!(memory.symbols.is_empty(), "{rel}");
        }
    }

    /// `import_repo(root)` restricted to the containers of `wanted`: what `import_files` must
    /// return (the pre-#288 implementation, kept as the oracle).
    fn restricted(full: &Snapshot, wanted: &[&str]) -> Snapshot {
        let containers: BTreeMap<_, _> = full
            .containers
            .iter()
            .filter(|(_, c)| wanted.contains(&c.path_meta.as_str()))
            .map(|(id, c)| (id.clone(), c.clone()))
            .collect();
        let symbols = full
            .symbols
            .iter()
            .filter(|(_, s)| containers.contains_key(&s.container_id))
            .map(|(id, s)| (id.clone(), s.clone()))
            .collect();
        let mut snap = Snapshot {
            snapshot_id: String::new(),
            symbols,
            containers,
        };
        snap.compute_id();
        snap
    }

    /// A Cargo workspace exercising every cross-crate reference form plus id collisions.
    fn write_cross_crate_workspace(root: &Path) {
        let manifest = |name: &str, deps: &str| {
            format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n{deps}")
        };
        let on_lib_a = "[dependencies]\nlib_a = { path = \"../lib_a\" }\n";
        write(
            root,
            "Cargo.toml",
            "[workspace]\nmembers = [\"crates/lib_a\", \"crates/app_b\", \"crates/ext_c\"]\nresolver = \"2\"\n",
        );
        write(root, "crates/lib_a/Cargo.toml", &manifest("lib_a", ""));
        write(
            root,
            "crates/lib_a/src/lib.rs",
            "pub mod inner;\npub mod prelude;\npub mod shapes;\n\npub use inner::scale;\n\n#[macro_export]\nmacro_rules! doubled {\n    ($x:expr) => {\n        $crate::scale($x) * 2\n    };\n}\n",
        );
        write(
            root,
            "crates/lib_a/src/inner.rs",
            "pub fn scale(x: u32) -> u32 {\n    x * 2\n}\n\npub struct Counter(pub u32);\n\nimpl Counter {\n    pub fn bump(&mut self) -> u32 {\n        self.0 += 1;\n        scale(self.0)\n    }\n}\n",
        );
        write(
            root,
            "crates/lib_a/src/shapes.rs",
            "pub trait Shape {\n    fn area(&self) -> u32;\n}\n\npub struct Square(pub u32);\n\nimpl Shape for Square {\n    fn area(&self) -> u32 {\n        crate::scale(self.0)\n    }\n}\n",
        );
        write(
            root,
            "crates/lib_a/src/prelude.rs",
            "pub use crate::inner::*;\n",
        );
        // Both slug to `crates_lib_a_src_a_b`: the later file takes a hashed id.
        write(root, "crates/lib_a/src/a_b.rs", "pub fn twin() {}\n");
        write(root, "crates/lib_a/src/a-b.rs", "pub fn twin() {}\n");
        write(
            root,
            "crates/app_b/Cargo.toml",
            &manifest("app_b", on_lib_a),
        );
        write(
            root,
            "crates/app_b/src/lib.rs",
            "use lib_a::inner::{self, Counter};\nuse lib_a::scale as s;\nuse lib_a::shapes::Shape;\n\npub fn total() -> u32 {\n    lib_a::scale(1) + s(2) + inner::scale(3)\n}\n\npub fn counter() -> u32 {\n    let mut c = Counter(0);\n    c.bump()\n}\n\npub fn area() -> u32 {\n    lib_a::shapes::Square(2).area()\n}\n\npub fn macro_total() -> u32 {\n    lib_a::doubled!(3)\n}\n\npub fn glob_total() -> u32 {\n    use lib_a::prelude::*;\n    scale(4)\n}\n\npub fn assoc() -> u32 {\n    Counter::extra(&Counter(1))\n}\n",
        );
        write(
            root,
            "crates/app_b/tests/it.rs",
            "#[test]\nfn checks_total() {\n    assert!(app_b::total() > 0);\n}\n",
        );
        // `app_b` does not depend on `ext_c`, yet `ext_c`'s trait impl adds `Counter::extra`.
        write(
            root,
            "crates/ext_c/Cargo.toml",
            &manifest("ext_c", on_lib_a),
        );
        write(
            root,
            "crates/ext_c/src/lib.rs",
            "pub trait Extra {\n    fn extra(&self) -> u32;\n}\n\nimpl Extra for lib_a::inner::Counter {\n    fn extra(&self) -> u32 {\n        self.0\n    }\n}\n",
        );
    }

    /// `import_files` is `import_repo` restricted to `wanted`, byte for byte (ids, refs,
    /// `dep_order`, `version_hash`, `container_hash`, snapshot id), for every single file and
    /// for multi-file sets of a multi-crate workspace with cross-crate refs, `pub use`
    /// re-exports, globs, `mod` trees, an integration test and colliding id slugs.
    #[test]
    fn import_files_equals_the_restricted_full_import() {
        use crate::model::EdgeKind::{Calls, References};
        let root = scratch("import-files-differential");
        write_cross_crate_workspace(&root);
        let full = import_repo(&root).unwrap();
        let rels = walk_rs_files(&root).unwrap();
        assert_eq!(rels.len(), 9, "{rels:?}");
        let mut sets: Vec<Vec<&str>> = rels.iter().map(|rel| vec![rel.as_str()]).collect();
        sets.push(rels.iter().map(String::as_str).collect());
        sets.push(vec!["crates/app_b/src/lib.rs", "crates/lib_a/src/inner.rs"]);
        sets.push(vec!["crates/lib_a/src/a-b.rs", "crates/lib_a/src/a_b.rs"]);
        sets.push(vec!["crates/app_b/src/gone.rs"]);
        for set in &sets {
            let wanted: Vec<String> = set.iter().map(|rel| format!("./{rel}")).collect();
            let fast = import_files(&root, &wanted).unwrap();
            assert_eq!(fast, restricted(&full, set), "{set:?}");
        }

        // The cross-crate edges the equivalence covers are really there.
        let find = |path: &str, name: &str| {
            full.symbols
                .values()
                .find(|sv| {
                    sv.display_name == name && full.containers[&sv.container_id].path_meta == path
                })
                .unwrap_or_else(|| panic!("{path}::{name}"))
        };
        let app = "crates/app_b/src/lib.rs";
        let edge = |from: &SymbolVersion, to: &SymbolVersion, kind: crate::model::EdgeKind| {
            assert!(
                from.refs
                    .iter()
                    .any(|e| e.to == to.symbol_id && e.kind == kind),
                "{} -> {} ({kind:?}): {:?}",
                from.display_name,
                to.display_name,
                from.refs
            );
        };
        let scale = find("crates/lib_a/src/inner.rs", "scale");
        edge(find(app, "total"), scale, Calls);
        edge(find(app, "glob_total"), scale, Calls);
        // A tuple-struct constructor is a call of the type.
        edge(
            find(app, "counter"),
            find("crates/lib_a/src/inner.rs", "Counter"),
            Calls,
        );
        edge(
            find(app, "area"),
            find("crates/lib_a/src/shapes.rs", "Square"),
            Calls,
        );
        edge(
            find(app, "macro_total"),
            find("crates/lib_a/src/lib.rs", "doubled"),
            References,
        );
        edge(
            find(app, "assoc"),
            find("crates/ext_c/src/lib.rs", "extra"),
            Calls,
        );
        edge(
            find("crates/app_b/tests/it.rs", "checks_total"),
            find(app, "total"),
            Calls,
        );
        let twins: BTreeSet<&str> = full
            .containers
            .values()
            .filter(|c| c.path_meta.ends_with("/a_b.rs") || c.path_meta.ends_with("/a-b.rs"))
            .map(|c| c.container_id.as_str())
            .collect();
        assert_eq!(twins.len(), 2, "{twins:?}");
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn walk_respects_gitignore_and_skips_deleted_tracked_files() {
        let root = scratch("gitignore");
        write(&root, "src/lib.rs", "pub fn a() {}\n");
        write(&root, "src/gone.rs", "pub fn g() {}\n");
        write(&root, "generated/out.rs", "pub fn gen() {}\n");
        write(&root, "src/nested/.gitignore", "local_*.rs\n");
        write(&root, "src/nested/keep.rs", "pub fn k() {}\n");
        write(&root, "src/nested/local_tmp.rs", "pub fn t() {}\n");
        write(&root, "target/debug/build.rs", "fn main() {}\n");
        write(&root, ".gitignore", "generated/\n");
        let git = |args: &[&str]| {
            sace_host::command("git")
                .arg("-C")
                .arg(&root)
                .args(args)
                .output()
                .unwrap()
        };
        if !git(&["init", "-q"]).status.success() {
            return; // git unavailable: the walk fallback is covered by every other import test
        }
        git(&["add", "src/gone.rs"]);
        fs::remove_file(root.join("src/gone.rs")).unwrap();

        assert_eq!(
            walk_rs_files(&root).unwrap(),
            vec!["src/lib.rs".to_string(), "src/nested/keep.rs".to_string()]
        );
        let _ = fs::remove_dir_all(&root);
    }

    /// Worth-style layout: `**/target/` is ignored, but tracked source lives in a module dir
    /// named `target` (force-added / re-included). Git already applied `.gitignore`, so the
    /// tracked file must be imported while real build output stays out.
    #[test]
    fn walk_keeps_tracked_source_under_target_dirs() {
        let root = scratch("tracked-target");
        write(&root, "Cargo.toml", "[package]\nname = \"x\"\n");
        write(&root, "src/lib.rs", "pub mod target;\n");
        write(&root, "src/target/mod.rs", "pub fn native_basis() {}\n");
        write(&root, "target/debug/junk.rs", "fn junk() {}\n");
        write(
            &root,
            "target/CACHEDIR.TAG",
            "Signature: 8a477f597d28d172789f06886806bc55\n",
        );
        write(&root, ".gitignore", "**/target/\n!src/target/mod.rs\n");
        let git = |args: &[&str]| {
            sace_host::command("git")
                .arg("-C")
                .arg(&root)
                .args(args)
                .output()
                .unwrap()
        };
        if !git(&["init", "-q"]).status.success() {
            return;
        }
        // A `!` rule cannot re-include a file under an ignored directory: git does not list it
        // until it is tracked, which is exactly the Worth case (`git add -f`).
        assert!(
            !walk_rs_files(&root)
                .unwrap()
                .contains(&"src/target/mod.rs".to_string())
        );
        assert!(git(&["add", "-f", "src/target/mod.rs"]).status.success());
        assert_eq!(
            walk_rs_files(&root).unwrap(),
            vec!["src/lib.rs".to_string(), "src/target/mod.rs".to_string()]
        );
        let g = git_files(&root).unwrap();
        assert!(g.tracked.contains("src/target/mod.rs"));
        assert!(!g.untracked.iter().any(|f| f.starts_with("target/")));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn walk_fallback_skips_only_build_output_target_dirs() {
        let root = scratch("plain-target");
        write(&root, "Cargo.toml", "[package]\nname = \"x\"\n");
        write(&root, "src/lib.rs", "pub mod target;\n");
        write(&root, "src/target/mod.rs", "pub fn native_basis() {}\n");
        write(&root, "target/debug/junk.rs", "fn junk() {}\n");
        write(
            &root,
            "sub/target/CACHEDIR.TAG",
            "Signature: 8a477f597d28d172789f06886806bc55\n",
        );
        write(&root, "sub/target/x.rs", "fn x() {}\n");
        assert_eq!(
            walk_rs_files(&root).unwrap(),
            vec!["src/lib.rs".to_string(), "src/target/mod.rs".to_string()]
        );
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn walk_falls_back_outside_git() {
        let root = scratch("plain");
        write(&root, "a.rs", "fn a() {}\n");
        write(&root, "node_modules/x.rs", "fn x() {}\n");
        write(&root, "cdk.out/y.rs", "fn y() {}\n");
        write(&root, ".hidden/z.rs", "fn z() {}\n");
        // A dir outside any git worktree (temp dir): git ls-files fails -> recursive walk.
        assert_eq!(walk_rs_files(&root).unwrap(), vec!["a.rs".to_string()]);
        let _ = fs::remove_dir_all(&root);
    }
}
