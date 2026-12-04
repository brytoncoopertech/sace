//! Deterministic one-way projection of a Rust container to `.rs` source + byte-exact `SymbolMap`.
//!
//! Layout: `external_imports` (inner attributes, `use`, `extern crate`) one per line, a blank
//! line, then every live symbol body in `(order_rank, symbol_id)` order separated by blank lines.
//! Re-importing the projection yields the same snapshot (fixed point).
//!
//! An `impl`'s associated items are child symbols: the parent body holds only the impl's own
//! text and each child's `order_rank` is its structural slot (`sace_host::cut_children`), so no
//! marker text is ever stored in a body. Stores imported by an adapter version that embedded slot
//! comments in impl bodies must re-import those containers (`sync_from_git` or a re-promotion);
//! their legacy comments would otherwise project as ordinary text.

use crate::model::SnapshotExt as _;
use crate::model::{ProjectedContainer, Snapshot, SymbolMapEntry, SymbolVersion};
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub(crate) struct Projection {
    pub path: String,
    pub text: String,
    pub map: Vec<SymbolMapEntry>,
}

pub(crate) fn project(snap: &Snapshot, container_id: &str) -> Result<Projection, String> {
    project_with(snap, container_id, &snap.container_symbols(container_id))
}

fn append_mapped(
    text: &mut String,
    map: &mut Vec<SymbolMapEntry>,
    source: &str,
    symbol_id: Option<&str>,
    line_offset: u32,
) {
    if source.is_empty() {
        return;
    }
    let start_byte = text.len();
    text.push_str(source);
    map.push(SymbolMapEntry {
        start_byte,
        end_byte: text.len(),
        line_offset,
        symbol_id: symbol_id.map(String::from),
    });
}

/// Project an `impl` and its child symbols: the parent body is the impl's own text (children cut
/// out at import, see [`crate::import`]); each child goes back at the byte its slot rank names
/// ([`sace_host::place_children`], relative to the impl's own items as re-parsed from the stored
/// parent body). A child without a slot rank (created after import, or imported by an adapter
/// version that predates slot ranks) is appended before the closing brace on its own line. A
/// parent that no longer parses places its children against the whole text; none is dropped.
fn project_impl(
    parent: &SymbolVersion,
    children: &[&SymbolVersion],
    text: &mut String,
    map: &mut Vec<SymbolMapEntry>,
) {
    // Trailing whitespace belongs to the separator, never to a body (#261).
    let body = parent.body.trim_end();
    let parent_id = Some(parent.symbol_id.as_str());
    let parsed = crate::extract::impl_member_layout(body);
    let close = parsed
        .as_ref()
        .map_or(body.len(), |layout| layout.region.end);
    let layout = parsed.unwrap_or_else(|| sace_host::MemberLayout {
        region: 0..body.len(),
        own: Vec::new(),
    });
    let ranks: Vec<u64> = children.iter().map(|child| child.order_rank).collect();
    let placed = sace_host::place_children(body, &layout, &ranks);
    let mut cursor = 0;
    let mut parent_line = 1;
    let mut emit_parent = |text: &mut String, map: &mut Vec<SymbolMapEntry>, end: usize| {
        let gap = body.get(cursor..end).unwrap_or_default();
        append_mapped(text, map, gap, parent_id, parent_line);
        parent_line += newlines(gap.as_bytes());
        cursor = end.max(cursor);
        parent_line
    };
    let mut appended = Vec::new();
    for (child, offset) in children.iter().zip(&placed) {
        match offset {
            Some(offset) => {
                emit_parent(text, map, *offset);
                append_mapped(text, map, child.body.trim_end(), Some(&child.symbol_id), 1);
            }
            None => appended.push(*child),
        }
    }
    if !appended.is_empty() {
        // Every placed offset is at most `close`, so the insertion point never precedes them.
        let floor = placed.iter().flatten().copied().max().unwrap_or(0);
        let close = close.max(floor);
        let line_start = body[..close].rfind('\n').map_or(0, |i| i + 1);
        let insert = if line_start >= floor && body[line_start..close].trim().is_empty() {
            line_start
        } else {
            close
        };
        let line = emit_parent(text, map, insert);
        if !text.ends_with('\n') {
            append_mapped(text, map, "\n", parent_id, line);
        }
        for child in appended {
            append_mapped(text, map, "    ", parent_id, line);
            append_mapped(text, map, child.body.trim_end(), Some(&child.symbol_id), 1);
            append_mapped(text, map, "\n", parent_id, line);
        }
    }
    emit_parent(text, map, body.len());
}

/// The projected text of an `impl` with its children (for separator decisions).
fn impl_text(parent: &SymbolVersion, children: &[&SymbolVersion]) -> String {
    let mut text = String::new();
    project_impl(parent, children, &mut text, &mut Vec::new());
    text
}

/// [`project`] with the container's live symbols already grouped (see
/// [`Snapshot::symbols_by_container`]), so projecting every container stays `O(S log S)`.
pub(crate) fn project_with(
    snap: &Snapshot,
    container_id: &str,
    syms: &[&SymbolVersion],
) -> Result<Projection, String> {
    let ctr = snap
        .containers
        .get(container_id)
        .ok_or_else(|| format!("container not found: {container_id}"))?;
    let mut roots = Vec::new();
    let mut children: BTreeMap<&str, Vec<&SymbolVersion>> = BTreeMap::new();
    for &symbol in syms {
        if let Some(parent) = &symbol.parent_id {
            children.entry(parent).or_default().push(symbol);
        } else {
            roots.push(symbol);
        }
    }
    let elements = layout(&ctr.external_imports, &roots);
    let mut text = String::new();
    let mut map = Vec::with_capacity(elements.len());
    for (i, el) in elements.iter().enumerate() {
        let sep = elements
            .get(i + 1)
            .map_or("\n", |next| separator(el, next, &children));
        match el {
            Element::Symbol(sv) if sv.kind == "impl" => {
                let members = children.get(sv.symbol_id.as_str()).map(Vec::as_slice);
                project_impl(sv, members.unwrap_or_default(), &mut text, &mut map);
            }
            // Trailing whitespace belongs to the separator, never to a body or an import: a
            // body staged as `fn f() {}\n` must not project a stray blank line (#261).
            Element::Symbol(sv) => {
                let body = sv.body.trim_end();
                append_mapped(&mut text, &mut map, body, Some(&sv.symbol_id), 1);
            }
            Element::Inner(source) => {
                append_mapped(&mut text, &mut map, source.trim_end(), None, 0);
            }
            Element::Import(source) => {
                let (_, source) = split_import_gap(source);
                append_mapped(&mut text, &mut map, source.trim_end(), None, 0);
            }
        }
        text.push_str(sep);
        if let Some(entry) = map.last_mut() {
            entry.end_byte = text.len();
        }
    }
    Ok(Projection {
        path: ctr.path_meta.clone(),
        text,
        map,
    })
}

pub(crate) fn project_container(
    snap: &Snapshot,
    container_id: &str,
) -> Result<ProjectedContainer, String> {
    let p = project(snap, container_id)?;
    let mut files = BTreeMap::new();
    let mut maps = BTreeMap::new();
    files.insert(p.path.clone(), p.text);
    maps.insert(p.path, p.map);
    Ok(ProjectedContainer { files, maps })
}

/// Map an exact projected byte to a symbol and a 1-based line within its body.
pub(crate) fn locate_byte(
    p: &Projection,
    container_id: &str,
    line: u32,
    byte: usize,
) -> (String, u32) {
    if let Some(entry) = p
        .map
        .iter()
        .find(|entry| (entry.start_byte..entry.end_byte).contains(&byte))
        && let Some(id) = &entry.symbol_id
    {
        let offset = newlines(&p.text.as_bytes()[entry.start_byte..byte]);
        return (id.clone(), entry.line_offset + offset);
    }
    (container_id.to_string(), line.max(1))
}

/// Locate an LSP position, with 1-based lines and 0-based UTF-16 offsets.
pub(crate) fn locate_utf16(
    p: &Projection,
    container_id: &str,
    line: u32,
    column: usize,
) -> (String, u32) {
    let Some(start) = line_start(&p.text, line) else {
        return (container_id.to_string(), line.max(1));
    };
    let mut utf16 = 0;
    for (index, character) in p.text[start..].char_indices() {
        if character == '\n' {
            break;
        }
        if utf16 == column {
            return locate_byte(p, container_id, line, start + index);
        }
        utf16 += character.len_utf16();
    }
    locate(p, container_id, line)
}

/// Number of `\n` bytes in `bytes`, as a `u32` line delta (saturating).
fn newlines(bytes: &[u8]) -> u32 {
    bytes
        .iter()
        .fold(0_u32, |n, &b| n.saturating_add(u32::from(b == b'\n')))
}

fn line_start(text: &str, line: u32) -> Option<usize> {
    if line <= 1 {
        Some(0)
    } else {
        text.match_indices('\n')
            .nth(line as usize - 2)
            .map(|(newline, _)| newline + 1)
    }
}

/// Map a 1-based line of a projected file to the item at its first non-indentation byte.
pub(crate) fn locate(p: &Projection, container_id: &str, line: u32) -> (String, u32) {
    let Some(start) = line_start(&p.text, line) else {
        return (container_id.to_string(), line.max(1));
    };
    let source = &p.text[start..];
    let indent = source.len() - source.trim_start_matches([' ', '\t']).len();
    locate_byte(p, container_id, line, start + indent)
}

/// `order_rank` layout of an imported Rust item: bits `0..32` are the item index; bits
/// `32..44` ([`import_slots`]) count the "slot" imports (a `use` written after the first item,
/// e.g. `mod a;` / `use a::X;` / `fn f`) that the projection emits before the symbol; bits
/// `44..52` ([`trailing_imports`], read from the LAST symbol only) count the slot imports after
/// the last item (a crate root of `mod`s followed by `pub use` re-exports). Everything stays
/// below `2^53`, so the rank survives JSON consumers that use doubles.
///
/// Ranks from older imports, and from `next_order_rank` (`max + 1`), keep their high part, so
/// they never claim an import; a deleted symbol leaves a gap far below `1 << 32`, so it never
/// shifts an import past a surviving item.
pub(crate) const IMPORT_SLOT_SHIFT: u32 = 32;

/// Number of slot imports projected before a symbol of rank `order_rank`.
/// A member slot rank (`sace_host::SLOT_RANK_FLAG`, e.g. a top-level item created with a child's
/// `max + 1` rank) claims no import.
pub(crate) fn import_slots(order_rank: u64) -> u64 {
    if sace_host::is_slot_rank(order_rank) {
        return 0;
    }
    (order_rank >> IMPORT_SLOT_SHIFT) & ((1 << (TRAILING_IMPORT_SHIFT - IMPORT_SLOT_SHIFT)) - 1)
}

/// `s` without leading whitespace and plain (non-inner-doc) comments.
pub(crate) fn strip_leading_comments(mut s: &str) -> &str {
    loop {
        s = s.trim_start();
        if s.starts_with("//") && !s.starts_with("//!") {
            s = s.find('\n').map_or("", |i| &s[i + 1..]);
        } else if s.starts_with("/*") && !s.starts_with("/*!") {
            s = s.find("*/").map_or("", |i| &s[i + 2..]);
        } else {
            return s;
        }
    }
}

/// Is this `external_imports` entry a shebang or an inner attribute (`#![..]`, `//!`, `/*!`)?
/// Those are always projected first, whatever their position in the list.
pub(crate) fn is_inner_entry(entry: &str) -> bool {
    let core = strip_leading_comments(entry);
    core.starts_with("#!") || core.starts_with("//!") || core.starts_with("/*!")
}

/// May this import sit between items? `extern crate` (whose `#[macro_use]` is textually
/// scoped) and inner attributes always stay in the header.
pub(crate) fn slot_eligible(entry: &str) -> bool {
    !is_inner_entry(entry) && !strip_leading_comments(entry).contains("extern crate")
}

/// One projected chunk of a container.
#[derive(Debug, Clone, Copy)]
enum Element<'a> {
    Inner(&'a str),
    Import(&'a str),
    Symbol(&'a SymbolVersion),
}

/// Separator after `a` when `b` follows. Import runs preserve recorded blank lines and
/// default to a single newline. A blank line separates inner docs (`//!`) from inner
/// attributes (`#![..]`) and follows the inner-attribute block.
/// Consecutive single-line items of one kind (`mod a;` / `mod b;`, `const`s, type aliases,
/// macro calls) are tight. Everything else is separated by one blank line.
fn separator<'a>(
    a: &Element<'_>,
    b: &Element<'a>,
    children: &BTreeMap<&str, Vec<&SymbolVersion>>,
) -> &'a str {
    let multiline = |sv: &SymbolVersion| match children.get(sv.symbol_id.as_str()) {
        Some(members) if sv.kind == "impl" => impl_text(sv, members).contains('\n'),
        _ => sv.body.trim_end().contains('\n'),
    };
    let tight = match (a, b) {
        (Element::Inner(x), Element::Inner(y)) => !is_inner_doc(x) || is_inner_doc(y),
        (Element::Import(_), Element::Import(entry)) => {
            return split_import_gap(entry).0.unwrap_or("\n");
        }
        (Element::Symbol(x), Element::Symbol(y)) => {
            x.kind == y.kind && !multiline(x) && !multiline(y)
        }
        _ => false,
    };
    if tight { "\n" } else { "\n\n" }
}

/// Projection order of a container: inner attributes, header imports, then every symbol in
/// `(order_rank, symbol_id)` order, each preceded by the slot imports its rank asks for, then
/// the trailing imports (see [`IMPORT_SLOT_SHIFT`]). The slot imports are the LAST slot-eligible entries of the list; when
/// the list holds fewer than the ranks ask for (an import was removed), the earliest symbols are
/// served first, and when it holds more (an import was added) the extra ones stay in the header.
/// Either way an import only ever moves earlier, never later.
fn layout<'a>(imports: &'a [String], syms: &[&'a SymbolVersion]) -> Vec<Element<'a>> {
    let inner: Vec<bool> = imports.iter().map(|e| is_inner_entry(e)).collect();
    let eligible: Vec<bool> = imports.iter().map(|e| slot_eligible(e)).collect();
    // A root carrying a member slot rank (created with a child's `max + 1`) sorts last but never
    // owns the trailing imports: the last import-encoded rank does.
    let last = syms
        .iter()
        .map(|s| s.order_rank)
        .filter(|rank| !sace_host::is_slot_rank(*rank))
        .max()
        .unwrap_or(0);
    let before = syms
        .iter()
        .map(|s| import_slots(s.order_rank))
        .max()
        .unwrap_or(0);
    let demand = before + trailing_imports(last);
    let slotted = demand.min(eligible.iter().filter(|e| **e).count() as u64);
    let mut is_slot = vec![false; imports.len()];
    let mut left = slotted;
    for (slot, ok) in is_slot.iter_mut().zip(&eligible) {
        if left == 0 {
            break;
        }
        if *ok {
            *slot = true;
            left -= 1;
        }
    }
    let mut out: Vec<Element<'a>> = Vec::with_capacity(imports.len() + syms.len());
    for (i, e) in imports.iter().enumerate() {
        if inner[i] {
            out.push(Element::Inner(e));
        }
    }
    for (i, e) in imports.iter().enumerate() {
        if !inner[i] && !is_slot[i] {
            out.push(Element::Import(e));
        }
    }
    let mut slots = imports
        .iter()
        .zip(&is_slot)
        .filter(|(_, s)| **s)
        .map(|(e, _)| e.as_str());
    let mut emitted = 0u64;
    for sv in syms {
        while emitted < import_slots(sv.order_rank).min(slotted) {
            if let Some(e) = slots.next() {
                out.push(Element::Import(e));
            }
            emitted += 1;
        }
        out.push(Element::Symbol(sv));
    }
    out.extend(slots.map(Element::Import));
    out
}

/// See [`IMPORT_SLOT_SHIFT`]: bit offset of the trailing-import count.
pub(crate) const TRAILING_IMPORT_SHIFT: u32 = 44;

/// Capacity of the [`import_slots`] field.
pub(crate) const MAX_SLOT_IMPORTS: u64 = (1 << (TRAILING_IMPORT_SHIFT - IMPORT_SLOT_SHIFT)) - 1;

/// Capacity of the [`trailing_imports`] field.
pub(crate) const MAX_TRAILING_IMPORTS: u64 = 0xff;

/// Number of slot imports projected after the last symbol, when `order_rank` is its rank.
pub(crate) fn trailing_imports(order_rank: u64) -> u64 {
    if sace_host::is_slot_rank(order_rank) {
        return 0;
    }
    (order_rank >> TRAILING_IMPORT_SHIFT) & 0xff
}

/// `order_rank` of item `index` with `before` slot imports ahead of it and `trailing` slot
/// imports after it (only meaningful on the last item). Counts are clamped to their fields;
/// [`crate::extract::extract_file`] hoists the excess into the header.
pub(crate) fn encode_rank(index: u64, before: u64, trailing: u64) -> u64 {
    (index & 0xffff_ffff)
        | (before.min(MAX_SLOT_IMPORTS) << IMPORT_SLOT_SHIFT)
        | (trailing.min(MAX_TRAILING_IMPORTS) << TRAILING_IMPORT_SHIFT)
}

/// Is this entry an inner doc comment (`//!`, `/*!`)?
fn is_inner_doc(entry: &str) -> bool {
    let core = strip_leading_comments(entry);
    core.starts_with("//!") || core.starts_with("/*!")
}

/// Split the original blank-line gap from an import so projection can reuse it only
/// when the import still follows another import.
fn split_import_gap(entry: &str) -> (Option<&str>, &str) {
    let source = entry.trim_start();
    let gap = &entry[..entry.len() - source.len()];
    if gap.split('\n').nth(2).is_some() {
        (Some(gap), source)
    } else {
        (None, entry)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::import::build_snapshot;

    fn import(src: &str) -> Snapshot {
        build_snapshot(&[("src/lib.rs".to_string(), src.to_string())])
    }

    fn text(snap: &Snapshot) -> String {
        project(snap, "ctr_src_lib").unwrap().text
    }

    fn sym<'a>(snap: &'a Snapshot, name: &str) -> &'a SymbolVersion {
        snap.symbols
            .values()
            .find(|s| s.display_name == name)
            .unwrap_or_else(|| panic!("no {name}"))
    }

    /// Worth-style crate root: `mod` declarations, THEN `use` re-exports, then items. The old
    /// projection hoisted every `use` above the `mod`s and put a blank line between every item.
    const WORTH_ROOT: &str = "//! Crate docs.\n//!\n//! More docs.\n\n\
        #![allow(dead_code)]\n\n\
        pub mod a;\nmod b;\n\n\
        pub use a::Thing;\nuse std::fmt;\n\n\
        /// The answer.\npub const ANSWER: u8 = 42;\n\npub const OTHER: u8 = 1;\npub const THIRD: u8 = 2;\n\n\
        pub fn f() -> fmt::Result {\n    Ok(())\n}\n\n\
        use std::io;\n\n\
        pub fn g() -> io::Result<()> {\n    Ok(())\n}\n";

    #[test]
    fn full_projection_keeps_mod_use_interleaving_byte_exact() {
        let snap = import(WORTH_ROOT);
        assert_eq!(text(&snap), WORTH_ROOT);
        let reimported = import(&text(&snap));
        assert_eq!(reimported.snapshot_id, snap.snapshot_id, "fixed point");
        assert_eq!(sym(&snap, "a").order_rank, 0);
        assert_eq!(sym(&snap, "b").order_rank, 1);
        assert_eq!(
            sym(&snap, "ANSWER").order_rank,
            2 + (2 << IMPORT_SLOT_SHIFT)
        );
        assert_eq!(sym(&snap, "g").order_rank, 6 + (3 << IMPORT_SLOT_SHIFT));
        let map = project(&snap, "ctr_src_lib").unwrap().map;
        let t = text(&snap);
        for e in &map {
            if let Some(sid) = &e.symbol_id {
                let chunk = &t[e.start_byte..e.end_byte];
                assert!(chunk.starts_with(&snap.symbols[sid].body), "{sid}");
                assert!(
                    chunk[snap.symbols[sid].body.len()..]
                        .bytes()
                        .all(|b| b == b'\n')
                );
            }
        }
    }

    /// #260: trivia after the last element (an appended `// bench`) belongs to that element, so
    /// appending it is a real symbol / import change and the file projects byte-exactly.
    #[test]
    fn trailing_comments_after_the_last_element_round_trip() {
        for source in [
            "pub fn f() {}\n// bench\n",
            "pub fn f() {} // same line\n",
            "pub fn f() {}\n\n/* block */\n// two\n",
            "impl Foo {\n    fn m() {}\n}\n// after impl\n",
            "mod a;\n\npub use a::X;\n// after a trailing import\n",
            "use std::fmt;\n// header only\n",
            "#![allow(dead_code)]\n// inner only\n",
            "#!/usr/bin/env run-cargo-script\n// after shebang\n",
            "// only a comment\n",
        ] {
            let snap = import(source);
            assert_eq!(text(&snap), source, "{source:?}");
            let reimported = import(&text(&snap));
            assert_eq!(reimported.snapshot_id, snap.snapshot_id, "{source:?}");
        }
        let before = import("pub fn f() {}\n");
        let after = import("pub fn f() {}\n// bench\n");
        assert_eq!(sym(&after, "f").body, "pub fn f() {}\n// bench");
        assert_ne!(sym(&before, "f").body, sym(&after, "f").body);
    }

    /// #261: a body staged with a trailing newline (the P8 benchmark's `create_symbol` body
    /// `pub fn benchmark_onboarding() -> u16 { 204 }\n`) projects without a stray blank line.
    #[test]
    fn bodies_with_trailing_newlines_project_without_stray_blank_lines() {
        let source = "pub fn benchmark_onboarding() -> u16 { 204 }\n";
        let mut snap = import(source);
        let id = sym(&snap, "benchmark_onboarding").symbol_id.clone();
        snap.symbols.get_mut(&id).unwrap().body = source.into();
        assert_eq!(text(&snap), source);

        let source = "pub fn a() {}\n\nimpl Foo {\n    fn m() {}\n}\n";
        let mut snap = import(source);
        for name in ["a", "m", "impl_Foo"] {
            let id = sym(&snap, name).symbol_id.clone();
            snap.symbols.get_mut(&id).unwrap().body.push_str("\n\n");
        }
        assert_eq!(text(&snap), source);
    }

    #[test]
    fn impl_members_round_trip_with_exact_maps() {
        let source = concat!(
            "struct Foo;\n\n",
            "#[allow(dead_code)]\n",
            "impl Foo { // header\n",
            "\t#![allow(unused)]\n",
            "\t/// The first method.\n",
            "\t#[cfg(any())]\n",
            "\tfn first(&self) {} // keep\n",
            "\n",
            "    // interstitial\n",
            "    const FLAG: bool = true;\n",
            "    rust_macro! {}\n",
            "}\n\n",
            "impl Trait for Foo { type Item = u8; }\n",
        );
        let snap = import(source);
        let parent = sym(&snap, "impl_Foo");
        let method = snap
            .symbols
            .values()
            .find(|sv| {
                sv.parent_id.as_deref() == Some(&parent.symbol_id) && sv.display_name == "first"
            })
            .expect("method is a child of the impl");
        assert_eq!(method.doc, "The first method.");
        assert_eq!(method.contract.surface, "#[cfg(any())] fn first(&self);");
        assert_eq!(text(&snap), source);
        assert_eq!(import(&text(&snap)).snapshot_id, snap.snapshot_id);
        assert_eq!(
            snap.symbols
                .values()
                .filter(|sv| sv.parent_id.is_some())
                .count(),
            4
        );
        let projected = project(&snap, "ctr_src_lib").unwrap();
        assert_eq!(
            locate(&projected, "ctr_src_lib", 8),
            (method.symbol_id.clone(), 3)
        );
        let mapped = projected
            .map
            .iter()
            .find(|e| e.symbol_id.as_deref() == Some(&method.symbol_id))
            .unwrap();
        assert_eq!(
            &projected.text[mapped.start_byte..mapped.end_byte],
            method.body
        );
    }

    #[test]
    fn projects_edited_moved_and_added_impl_members() {
        let source = concat!(
            "impl Foo { fn first() {\n    work();\n} fn second() {} }\n",
            "\n",
            "impl Bar {}\n",
        );
        let mut snap = import(source);
        assert_eq!(text(&snap), source);

        let first = sym(&snap, "first").symbol_id.clone();
        let bar = sym(&snap, "impl_Bar").symbol_id.clone();
        let edited = snap.symbols.get_mut(&first).unwrap();
        edited.body = "fn changed() { /* edited */ }".into();
        edited.display_name = "changed".into();
        let projected = text(&snap);
        assert!(projected.contains("impl Foo { fn changed() { /* edited */ } fn second() {} }"));

        snap.symbols.get_mut(&first).unwrap().parent_id = Some(bar.clone());
        let projected = text(&snap);
        assert!(projected.contains("impl Foo {  fn second() {} }"));
        // A moved child keeps its slot rank: it lands at that slot of its new parent's (empty)
        // member region, inside the braces.
        assert!(projected.contains("impl Bar {fn changed() { /* edited */ }}"));
        assert!(syn::parse_file(&projected).is_ok(), "{projected}");
        // Without a slot rank (a child created after import) it is appended on its own line.
        snap.symbols.get_mut(&first).unwrap().order_rank = 7;
        let projected = text(&snap);
        assert!(projected.contains("impl Bar {\n    fn changed() { /* edited */ }\n}"));
        assert!(syn::parse_file(&projected).is_ok(), "{projected}");

        snap.symbols.get_mut(&first).unwrap().alive = false;
        assert_eq!(text(&snap), "impl Foo {  fn second() {} }\nimpl Bar {}\n");
    }

    /// The parent stores only its own text: no marker, every child placed back byte-exactly,
    /// next to an own (non-extracted) associated item.
    const IMPL_WITH_OWN: &str = concat!(
        "pub struct Foo;\n\n",
        "impl Foo {\n",
        "    const LIMIT: u32 = 3;\n",
        "    rust_macro!();\n",
        "\n",
        "    /// First.\n",
        "    pub fn first(&self) -> u32 {\n",
        "        Self::LIMIT\n",
        "    }\n",
        "\n",
        "    // between\n",
        "    fn second(&self) {}\n",
        "}\n",
    );

    fn child_names(snap: &Snapshot, parent: &str) -> Vec<String> {
        let parent = sym(snap, parent).symbol_id.clone();
        let mut children: Vec<&SymbolVersion> = snap
            .symbols
            .values()
            .filter(|sv| sv.parent_id.as_deref() == Some(parent.as_str()))
            .collect();
        children.sort_by(|a, b| (a.order_rank, &a.symbol_id).cmp(&(b.order_rank, &b.symbol_id)));
        children.iter().map(|sv| sv.display_name.clone()).collect()
    }

    #[test]
    fn impl_parent_body_holds_only_its_own_text_and_round_trips() {
        let snap = import(IMPL_WITH_OWN);
        let parent = sym(&snap, "impl_Foo");
        assert_eq!(
            parent.body,
            "impl Foo {\n    \n    \n\n    \n\n    // between\n    \n}"
        );
        assert!(!parent.body.contains("/*"), "{}", parent.body);
        assert_eq!(
            child_names(&snap, "impl_Foo"),
            ["LIMIT", "rust_macro", "first", "second"]
        );
        for name in ["LIMIT", "first", "second"] {
            assert!(
                sace_host::is_slot_rank(sym(&snap, name).order_rank),
                "{name}"
            );
        }
        assert_eq!(text(&snap), IMPL_WITH_OWN);
        assert_eq!(import(&text(&snap)).snapshot_id, snap.snapshot_id);
        let projected = project(&snap, "ctr_src_lib").unwrap();
        for name in ["LIMIT", "first", "second"] {
            let child = sym(&snap, name);
            let entry = projected
                .map
                .iter()
                .find(|e| e.symbol_id.as_deref() == Some(child.symbol_id.as_str()))
                .unwrap();
            assert_eq!(
                &projected.text[entry.start_byte..entry.end_byte],
                child.body,
                "{name}"
            );
        }
    }

    #[test]
    fn editing_the_impl_header_or_adding_own_items_keeps_children_in_place() {
        let mut snap = import(IMPL_WITH_OWN);
        let parent = sym(&snap, "impl_Foo").symbol_id.clone();
        let body = &mut snap.symbols.get_mut(&parent).unwrap().body;
        *body = body.replacen(
            "impl Foo {\n",
            "#[allow(dead_code)]\nimpl Foo {\n    type Extra = u8;\n",
            1,
        );
        let expected = IMPL_WITH_OWN.replacen(
            "impl Foo {\n",
            "#[allow(dead_code)]\nimpl Foo {\n    type Extra = u8;\n",
            1,
        );
        let projected = text(&snap);
        assert_eq!(projected, expected);
        assert!(syn::parse_file(&projected).is_ok(), "{projected}");
    }

    #[test]
    fn created_and_deleted_impl_children_keep_valid_code() {
        let mut snap = import(IMPL_WITH_OWN);
        // A child created after import (`next_order_rank`-style plain rank) goes before `}`.
        let mut created = sym(&snap, "second").clone();
        created.symbol_id = "sym_created".into();
        created.display_name = "third".into();
        created.body = "fn third(&self) {}".into();
        created.order_rank = 99;
        snap.symbols.insert(created.symbol_id.clone(), created);
        let projected = text(&snap);
        assert_eq!(
            projected,
            IMPL_WITH_OWN.replace(
                "    fn second(&self) {}\n}",
                "    fn second(&self) {}\n    fn third(&self) {}\n}"
            )
        );
        assert!(syn::parse_file(&projected).is_ok(), "{projected}");
        // Deleting a child removes exactly its text; the rest is untouched and parses.
        let first = sym(&snap, "first").symbol_id.clone();
        snap.symbols.get_mut(&first).unwrap().alive = false;
        let projected = text(&snap);
        assert!(!projected.contains("fn first"), "{projected}");
        assert!(!projected.contains("    /// First.\n"), "{projected}");
        assert!(projected.contains("    fn second(&self) {}\n    fn third(&self) {}\n}"));
        assert!(syn::parse_file(&projected).is_ok(), "{projected}");
        // A top-level item created with a child's `max + 1` rank claims no import slot.
        let mut item = sym(&snap, "Foo").clone();
        item.symbol_id = "sym_root".into();
        item.display_name = "late".into();
        item.body = "pub fn late() {}".into();
        item.order_rank = sym(&snap, "second").order_rank + 1;
        snap.symbols.insert(item.symbol_id.clone(), item);
        assert_eq!(import_slots(sym(&snap, "late").order_rank), 0);
        let projected = text(&snap);
        assert!(
            projected.ends_with("}\n\npub fn late() {}\n"),
            "{projected}"
        );
    }

    #[test]
    fn grouped_use_imports_round_trip_byte_for_byte() {
        let sources = [
            concat!(
                "use std::fmt;\n",
                "use std::{fs, path};\n",
                "\n",
                "use crate::local;\n",
                "\n",
                "fn f() {}\n",
            ),
            concat!(
                "mod local;\n",
                "\n",
                "pub use local::First;\n",
                "\n",
                "pub use local::Second;\n",
                "\n",
                "fn f() {}\n",
            ),
            concat!(
                "mod local;\n",
                "\n",
                "pub use local::First;\n",
                "\n",
                "pub use local::Second;\n",
            ),
            "use std::fmt;\n \t\n\nuse std::io;\n",
        ];
        for source in sources {
            let snapshot = import(source);
            let projected = text(&snapshot);
            assert_eq!(projected, source);
            assert_eq!(import(&projected).snapshot_id, snapshot.snapshot_id);
        }
    }

    #[test]
    fn header_only_files_keep_dense_ranks_and_hoist_late_extern_crates() {
        let src = "use std::fmt;\n\nfn a() {}\n\n#[macro_use]\nextern crate late;\n\nfn b() {}\n\nuse std::io;\n";
        let snap = import(src);
        assert_eq!(sym(&snap, "a").order_rank, 0, "header imports take no slot");
        assert_eq!(sym(&snap, "b").order_rank, encode_rank(1, 0, 1));
        assert_eq!(
            text(&snap),
            "use std::fmt;\n#[macro_use]\nextern crate late;\n\nfn a() {}\nfn b() {}\n\nuse std::io;\n"
        );
        let plain = import("use std::fmt;\n\nfn a() {}\n\nfn b() {\n    a();\n}\n");
        let ranks: Vec<u64> = ["a", "b"]
            .iter()
            .map(|n| sym(&plain, n).order_rank)
            .collect();
        assert_eq!(
            ranks,
            vec![0, 1],
            "unchanged dense ranks: no churn on re-import"
        );
    }

    /// `crates/sace-engine/src/lib.rs` shape: only `mod` declarations, then `pub use` re-exports.
    #[test]
    fn crate_root_of_mods_then_reexports_is_byte_exact() {
        let src = "//! Engine.\n\npub mod adapter;\npub mod commit;\n\npub use adapter::{\n    Clock, SimClock,\n};\npub use commit::CommitEngine;\n";
        let mut snap = import(src);
        assert_eq!(text(&snap), src);
        assert_eq!(import(&text(&snap)).snapshot_id, snap.snapshot_id);
        assert_eq!(trailing_imports(sym(&snap, "commit").order_rank), 2);
        // A new last symbol (`next_order_rank` = max + 1) keeps the re-exports at the end.
        let mut extra = sym(&snap, "commit").clone();
        extra.symbol_id = "sym_new".into();
        extra.display_name = "zeta".into();
        extra.body = "pub mod zeta;".into();
        extra.order_rank += 1;
        snap.symbols.insert(extra.symbol_id.clone(), extra);
        let t = text(&snap);
        assert!(
            t.find("pub mod zeta;").unwrap() < t.find("pub use commit").unwrap(),
            "{t}"
        );
        // Deleting the last symbol hoists the re-exports into the header: earlier, never later.
        snap.symbols.remove("sym_new");
        let commit = sym(&snap, "commit").symbol_id.clone();
        snap.symbols.get_mut(&commit).unwrap().alive = false;
        let t = text(&snap);
        assert!(
            t.find("pub use commit").unwrap() < t.find("pub mod adapter;").unwrap(),
            "{t}"
        );
        assert!(syn::parse_file(&t).is_ok(), "{t}");
    }

    #[test]
    fn import_edits_and_deletions_keep_a_valid_layout() {
        let mut snap = import(WORTH_ROOT);
        // Delete every symbol after the slot imports: the imports have nobody to precede, so
        // they go back to the header (earlier), never after a surviving item.
        for name in ["ANSWER", "OTHER", "THIRD", "f", "g"] {
            let id = sym(&snap, name).symbol_id.clone();
            snap.symbols.get_mut(&id).unwrap().alive = false;
        }
        let t = text(&snap);
        let pos = |s: &str| t.find(s).unwrap_or_else(|| panic!("{s} in {t}"));
        assert!(pos("use std::io;") < pos("pub mod a;"), "{t}");
        assert!(pos("pub use a::Thing;") < pos("pub mod a;"), "{t}");
        // An import removed from the list: the remaining slot import serves the first slot.
        let mut snap = import(WORTH_ROOT);
        let c = snap.containers.get_mut("ctr_src_lib").unwrap();
        c.external_imports.retain(|l| l != "use std::fmt;");
        // An inner attribute appended at the END of the list is still projected first.
        c.external_imports.push("#![deny(missing_docs)]".into());
        let t = text(&snap);
        assert!(t.starts_with("//! Crate docs."), "{t}");
        assert!(t.find("#![deny(missing_docs)]").unwrap() < t.find("pub mod a;").unwrap());
        let ok = syn::parse_file(&t);
        assert!(ok.is_ok(), "{t}");
        // An import appended by `update_container_imports` joins the header; the slot imports
        // keep their place after the `mod`s.
        let mut snap = import(WORTH_ROOT);
        let c = snap.containers.get_mut("ctr_src_lib").unwrap();
        c.external_imports.push("use std::mem;".into());
        let t = text(&snap);
        assert!(
            t.find("use std::mem;").unwrap() < t.find("pub mod a;").unwrap(),
            "{t}"
        );
        assert!(
            t.find("mod b;").unwrap() < t.find("pub use a::Thing;").unwrap(),
            "{t}"
        );
        assert!(
            t.find("use std::fmt;").unwrap() < t.find("/// The answer.").unwrap(),
            "{t}"
        );
        // A legacy (dense-rank) snapshot projects with every import in the header.
        let mut legacy = import(WORTH_ROOT);
        for sv in legacy.symbols.values_mut() {
            sv.order_rank &= (1 << IMPORT_SLOT_SHIFT) - 1;
        }
        let t = text(&legacy);
        assert!(
            t.find("use std::io;").unwrap() < t.find("pub mod a;").unwrap(),
            "{t}"
        );
    }

    #[test]
    fn docs_are_extracted_into_doc_and_kept_in_the_body() {
        let src = "/// Hello\n///   indented\n/// world\n#[derive(Debug)]\npub struct S;\n\n\
            /**\n * Block doc.\n *\n * Second paragraph.\n */\npub fn b() {}\n\n\
            #[doc = \"Attr doc.\"]\n#[doc(hidden)]\npub fn c() {}\n\n\
            // plain comment\npub fn d() {}\n\n\
            /// Outer.\npub mod m {\n    //! Inner.\n}\n";
        let snap = import(src);
        assert_eq!(sym(&snap, "S").doc, "Hello\n  indented\nworld");
        assert!(sym(&snap, "S").body.starts_with("/// Hello\n"));
        assert_eq!(sym(&snap, "b").doc, "Block doc.\n\nSecond paragraph.");
        assert_eq!(sym(&snap, "c").doc, "Attr doc.");
        assert_eq!(sym(&snap, "d").doc, "");
        assert_eq!(sym(&snap, "m").doc, "Outer.\nInner.");
        assert_eq!(
            text(&snap),
            src,
            "docs stay in the bodies: projection is byte-exact"
        );
        assert_eq!(
            crate::extract::doc_for("/// One.\n/// Two.\nfn x() {}"),
            "One.\nTwo."
        );
    }

    #[test]
    fn comment_and_inner_entry_classification() {
        assert_eq!(strip_leading_comments("// a\n/* b */ use x;"), "use x;");
        assert!(is_inner_entry("// SPDX\n//! Doc"));
        assert!(is_inner_entry("#![allow(x)]"));
        assert!(is_inner_entry("#!/usr/bin/env run-cargo-script"));
        assert!(!is_inner_entry("/// doc\nuse x;"));
        assert!(slot_eligible("pub use a::B;"));
        assert!(!slot_eligible("#[macro_use]\nextern crate c;"));
        assert!(!slot_eligible("//! doc"));
    }
}
