//! Per-file extraction: `syn::parse_file` → top-level items with byte-exact source slices,
//! deterministic names/namespaces, and syntactic contract surfaces.

use proc_macro2::Span;
use quote::ToTokens;
use syn::spanned::Spanned;
use syn::{Attribute, ImplItem, Item, TraitItem, Type, Visibility};

/// One top-level (non-import) item of a file.
#[derive(Debug, Clone)]
pub(crate) struct RawItem {
    pub kind: String,
    pub namespace: String,
    /// Base name before `#n` de-duplication.
    pub name: String,
    pub visibility: String,
    /// Exact source text: attached leading comments + attributes + the item itself.
    pub text: String,
    /// Clean prose of the item's doc attributes (`///`, `/** */`, `#[doc = ".."]`); the raw
    /// attributes stay in `text`.
    pub doc: String,
    /// Projection rank: the item index, plus (in the high bits, see
    /// [`crate::project::IMPORT_SLOT_SHIFT`]) how many `use` items appear between the first item
    /// and this one, so projection puts them back where they were.
    pub order_rank: u64,
}

pub(crate) struct ImplMember {
    pub info: ItemInfo,
    pub range: std::ops::Range<usize>,
    pub doc: String,
    pub surface: String,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct RawFile {
    /// Inner attributes (`#![...]`, `//!`), `use` and `extern crate` items, verbatim.
    pub external_imports: Vec<String>,
    pub items: Vec<RawItem>,
    pub parse_error: Option<String>,
}

/// Kind / namespace / name / visibility of a parsed item, or `None` for import-like items.
pub(crate) struct ItemInfo {
    pub kind: &'static str,
    pub namespace: &'static str,
    pub name: String,
    pub visibility: String,
}

/// Strip a UTF-8 BOM and a shebang line ourselves (so span offsets stay relative to `src`), then
/// parse. Returns `(byte offset of the parsed text inside src, shebang, file)`.
pub(crate) fn parse_source(src: &str) -> Result<(usize, Option<String>, syn::File), syn::Error> {
    let mut base = 0usize;
    if src.starts_with('\u{feff}') {
        base = '\u{feff}'.len_utf8();
    }
    let mut shebang = None;
    let rest = &src[base..];
    if rest.starts_with("#!") && !rest.starts_with("#![") {
        let end = rest.find('\n').unwrap_or(rest.len());
        shebang = Some(rest[..end].to_string());
        base += end;
    }
    let file = syn::parse_file(&src[base..])?;
    Ok((base, shebang, file))
}

pub(crate) fn span_range(span: Span, base: usize) -> (usize, usize) {
    let r = span.byte_range();
    (r.start + base, r.end + base)
}

/// Start of an item's leading trivia: comments directly preceding it (after the line on which the
/// previous element ended) stay attached to the item, so projection → re-import is a fixed point.
fn attach_start(src: &str, prev_end: usize, item_start: usize) -> usize {
    let gap = &src[prev_end..item_start];
    let mut from = 0usize;
    if prev_end > 0 {
        match gap.find('\n') {
            Some(nl) => from = nl + 1,
            None => return item_start,
        }
    }
    match gap[from..].find(|c: char| !c.is_whitespace()) {
        Some(i) => prev_end + from + i,
        None => item_start,
    }
}

pub(crate) fn item_info(item: &Item, rank: usize) -> Option<ItemInfo> {
    let mk = |kind, namespace, name: String, vis: &Visibility| ItemInfo {
        kind,
        namespace,
        name,
        visibility: vis_str(vis),
    };
    Some(match item {
        Item::Use(_) | Item::ExternCrate(_) => return None,
        Item::Fn(f) => mk("function", "value", f.sig.ident.to_string(), &f.vis),
        Item::Struct(s) => mk("struct", "type", s.ident.to_string(), &s.vis),
        Item::Enum(e) => mk("enum", "type", e.ident.to_string(), &e.vis),
        Item::Union(u) => mk("union", "type", u.ident.to_string(), &u.vis),
        Item::Trait(t) => mk("trait", "type", t.ident.to_string(), &t.vis),
        Item::TraitAlias(t) => mk("trait_alias", "type", t.ident.to_string(), &t.vis),
        Item::Type(t) => mk("type_alias", "type", t.ident.to_string(), &t.vis),
        Item::Const(c) => mk("const", "value", c.ident.to_string(), &c.vis),
        Item::Static(s) => mk("static", "value", s.ident.to_string(), &s.vis),
        Item::Mod(m) => mk("mod", "type", m.ident.to_string(), &m.vis),
        Item::Impl(i) => ItemInfo {
            kind: "impl",
            namespace: "impl",
            name: impl_name(i),
            visibility: "private".into(),
        },
        Item::Macro(m) => match &m.ident {
            Some(id) => ItemInfo {
                kind: "macro",
                namespace: "macro",
                name: id.to_string(),
                visibility: if m.attrs.iter().any(|a| a.path().is_ident("macro_export")) {
                    "pub".into()
                } else {
                    "private".into()
                },
            },
            None => ItemInfo {
                kind: "macro_call",
                namespace: "item",
                name: format!("__macro_{rank}"),
                visibility: "private".into(),
            },
        },
        Item::ForeignMod(_) => ItemInfo {
            kind: "foreign_mod",
            namespace: "item",
            name: format!("__extern_{rank}"),
            visibility: "private".into(),
        },
        _ => ItemInfo {
            kind: "item",
            namespace: "item",
            name: format!("__item_{rank}"),
            visibility: "private".into(),
        },
    })
}

pub(crate) fn vis_str(v: &Visibility) -> String {
    match v {
        Visibility::Public(_) => "pub".into(),
        Visibility::Inherited => "private".into(),
        Visibility::Restricted(r) => {
            let p = r.path.to_token_stream().to_string().replace(' ', "");
            if r.in_token.is_some() {
                format!("pub(in {p})")
            } else {
                format!("pub({p})")
            }
        }
    }
}

/// Stable deterministic impl name: `impl_Type` / `impl_Trait_for_Type`.
pub(crate) fn impl_name(i: &syn::ItemImpl) -> String {
    let ty = type_name(&i.self_ty);
    match &i.trait_ {
        Some((path, _)) => {
            let tr = path
                .segments
                .last()
                .map_or_else(|| "Trait".into(), |s| s.ident.to_string());
            let tr = if i.modifiers.polarity.is_some() {
                format!("not_{tr}")
            } else {
                tr
            };
            format!("impl_{tr}_for_{ty}")
        }
        None => format!("impl_{ty}"),
    }
}

pub(crate) fn type_name(t: &Type) -> String {
    match t {
        Type::Path(p) if p.qself.is_none() => p
            .path
            .segments
            .last()
            .map_or_else(|| "Type".into(), |s| s.ident.to_string()),
        Type::Reference(r) => type_name(&r.elem),
        Type::Paren(p) => type_name(&p.elem),
        Type::Group(g) => type_name(&g.elem),
        Type::Slice(s) => format!("slice_{}", type_name(&s.elem)),
        Type::Array(a) => format!("array_{}", type_name(&a.elem)),
        Type::Ptr(p) => format!("ptr_{}", type_name(&p.elem)),
        Type::Tuple(tp) if tp.elems.is_empty() => "unit".into(),
        Type::Tuple(tp) => format!(
            "tuple_{}",
            tp.elems.iter().map(type_name).collect::<Vec<_>>().join("_")
        ),
        Type::TraitObject(o) => format!("dyn_{}", bounds_name(o.bounds.iter())),
        Type::ImplTrait(o) => format!("impl_{}", bounds_name(o.bounds.iter())),
        other => sanitize(&other.to_token_stream().to_string()),
    }
}

fn bounds_name<'a>(mut b: impl Iterator<Item = &'a syn::TypeParamBound>) -> String {
    b.find_map(|b| match b {
        syn::TypeParamBound::Trait(t) => t.path.segments.last().map(|s| s.ident.to_string()),
        _ => None,
    })
    .unwrap_or_else(|| "Trait".into())
}

/// Map to `[A-Za-z0-9_]`, collapsing runs of other characters into one `_`.
pub(crate) fn sanitize(s: &str) -> String {
    let mut out = String::new();
    for c in s.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else if !out.ends_with('_') {
            out.push('_');
        }
    }
    let t = out.trim_matches('_').to_string();
    if t.is_empty() { "x".into() } else { t }
}

pub(crate) fn collapse(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Extract the top-level items of one `.rs` file. Unparseable files become one verbatim
/// `__file` symbol, so they still round-trip byte-exactly and `validate_scoped` reports them.
///
/// `external_imports` is laid out as: shebang and inner attributes, then the "slot" imports
/// written between or after items, then the header imports (every `use` / `extern crate` before
/// the first item, plus every later `extern crate`, which is hoisted), each group in file order. Each item's
/// `order_rank` carries the number of slot imports before it, and the last item's the number
/// after it (see [`crate::project::IMPORT_SLOT_SHIFT`]); a file whose imports all precede its
/// items keeps the dense ranks `0..n`. In a run of `use` items, a blank-line gap is
/// kept as leading whitespace on the following import. Trivia after the last element (an
/// appended comment) stays attached to that element, so it round-trips byte-exactly (#260).
pub(crate) fn extract_file(src: &str) -> RawFile {
    let (base, shebang, file) = match parse_source(src) {
        Ok(v) => v,
        Err(e) => {
            return RawFile {
                external_imports: Vec::new(),
                items: vec![RawItem {
                    kind: "verbatim_file".into(),
                    namespace: "item".into(),
                    name: "__file".into(),
                    visibility: "private".into(),
                    text: src.trim_end().to_string(),
                    doc: String::new(),
                    order_rank: 0,
                }],
                parse_error: Some(format!(
                    "{}:{}: {e}",
                    e.span().start().line,
                    e.span().start().column
                )),
            };
        }
    };
    let mut out = RawFile::default();
    if let Some(s) = shebang {
        out.external_imports.push(s);
    }
    let mut prev_end = base;
    for attr in &file.attrs {
        let (s, e) = span_range(attr.span(), base);
        let a = attach_start(src, prev_end, s);
        out.external_imports.push(src[a..e].to_string());
        prev_end = e;
    }
    let mut header: Vec<String> = Vec::new();
    let mut slotted: Vec<String> = Vec::new();
    // Slot-eligible imports seen after an item, waiting for the next item.
    let mut pending: Vec<String> = Vec::new();
    let mut slots_before = 0u64;
    let mut rank = 0usize;
    let mut prev_is_use = false;
    for (index, item) in file.items.iter().enumerate() {
        let (s, e) = span_range(item.span(), base);
        let a = attach_start(src, prev_end, s);
        let is_use = matches!(item, Item::Use(_));
        let gap = &src[prev_end..a];
        let start =
            if prev_is_use && is_use && gap.trim().is_empty() && gap.split('\n').nth(2).is_some() {
                prev_end
            } else {
                a
            };
        let mut text = src[start..e].to_string();
        if index + 1 == file.items.len() {
            text.push_str(src[e..].trim_end());
        }
        prev_end = e;
        prev_is_use = is_use;
        match item_info(item, rank) {
            None if out.items.is_empty() || !crate::project::slot_eligible(&text) => {
                header.push(text);
            }
            None => pending.push(text),
            Some(info) => {
                // Beyond the field's capacity, further slot imports are hoisted.
                let room = usize::try_from(crate::project::MAX_SLOT_IMPORTS - slots_before)
                    .unwrap_or(usize::MAX);
                let keep = pending.len().min(room);
                header.extend(pending.drain(keep..));
                slots_before += keep as u64;
                slotted.append(&mut pending);
                let order_rank = crate::project::encode_rank(rank as u64, slots_before, 0);
                rank += 1;
                out.items.push(RawItem {
                    kind: info.kind.into(),
                    namespace: info.namespace.into(),
                    name: info.name,
                    visibility: info.visibility,
                    doc: doc_of(item_attrs(item)),
                    text,
                    order_rank,
                });
            }
        }
    }
    // Imports after the last item are recorded on the last item's rank (excess: hoisted).
    if let Some(last) = out.items.last_mut() {
        let keep = pending
            .len()
            .min(usize::try_from(crate::project::MAX_TRAILING_IMPORTS).unwrap_or(usize::MAX));
        last.order_rank = crate::project::encode_rank(
            last.order_rank,
            crate::project::import_slots(last.order_rank),
            keep as u64,
        );
        header.extend(pending.drain(keep..));
        slotted.append(&mut pending);
    }
    header.append(&mut pending);
    out.external_imports.extend(slotted);
    out.external_imports.extend(header);
    if file.items.is_empty() {
        // No item: the trivia joins the last shebang / inner attribute, else stands alone.
        let tail = src[prev_end..].trim_end();
        match out.external_imports.last_mut() {
            Some(last) => last.push_str(tail),
            None if !tail.is_empty() => out.external_imports.push(tail.trim_start().to_string()),
            None => {}
        }
    }
    out
}

/// Parse a symbol body as exactly one item.
pub(crate) fn parse_single_item(body: &str) -> Result<Item, (u32, String)> {
    let file = syn::parse_file(body).map_err(|e| {
        let line = crate::check::line_u32(e.span().start().line.max(1));
        (line, format!("syntax error: {e}"))
    })?;
    if !file.attrs.is_empty() {
        return Err((
            1,
            "inner attributes (`#![...]`) are container imports, not symbol bodies".into(),
        ));
    }
    let mut items = file.items.into_iter();
    match (items.next(), items.next()) {
        (Some(it), None) => Ok(it),
        (None, _) => Err((1, "symbol body contains no Rust item".into())),
        (Some(_), Some(second)) => Err((
            crate::check::line_u32(second.span().start().line.max(1)),
            "symbol body must contain exactly one top-level Rust item".into(),
        )),
    }
}

// ── Contract surfaces ───────────────────────────────────────────────────────────────────────

fn slice(body: &str, s: usize, e: usize) -> &str {
    let s = s.min(body.len());
    let e = e.clamp(s, body.len());
    &body[s..e]
}

/// Parse exactly one associated item in its impl context.
pub(crate) fn parse_impl_member(body: &str) -> Result<ImplItem, (u32, String)> {
    let item: ImplItem = syn::parse_str(body).map_err(|e| {
        (
            crate::check::line_u32(e.span().start().line.max(1)),
            format!("syntax error: {e}"),
        )
    })?;
    if impl_member_info(&item).is_none() {
        return Err((1, "unsupported Rust impl member".into()));
    }
    Ok(item)
}

/// Byte position right after the item's outer attributes (doc comments included).
fn after_attrs(body: &str, attrs: &[Attribute], node_start: usize) -> usize {
    let end = attrs
        .iter()
        .filter(|a| matches!(a.style, syn::AttrStyle::Outer))
        .map(|a| span_range(a.span(), 0).1)
        .max()
        .unwrap_or(node_start)
        .max(node_start);
    match body[end..].find(|c: char| !c.is_whitespace()) {
        Some(i) => end + i,
        None => end,
    }
}

/// Non-doc outer attributes (e.g. `#[derive(Clone)]`, `#[cfg(test)]`) are part of the contract.
fn attrs_surface(body: &str, attrs: &[Attribute]) -> String {
    attrs
        .iter()
        .filter(|a| matches!(a.style, syn::AttrStyle::Outer) && !a.path().is_ident("doc"))
        .map(|a| {
            let (s, e) = span_range(a.span(), 0);
            collapse(slice(body, s, e))
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn join_surface(attrs: &str, core: String) -> String {
    if attrs.is_empty() {
        core
    } else {
        format!("{attrs} {core}")
    }
}

fn node_start(n: &impl Spanned) -> usize {
    span_range(n.span(), 0).0
}

fn node_end(n: &impl Spanned) -> usize {
    span_range(n.span(), 0).1
}

fn trait_item_surface(body: &str, ti: &TraitItem) -> String {
    match ti {
        TraitItem::Fn(f) => {
            let st = after_attrs(body, &f.attrs, node_start(ti));
            let core = format!("{};", collapse(slice(body, st, node_end(&f.sig))));
            join_surface(&attrs_surface(body, &f.attrs), core)
        }
        TraitItem::Const(c) => {
            let st = after_attrs(body, &c.attrs, node_start(ti));
            let core = format!("{};", collapse(slice(body, st, node_end(&c.ty))));
            join_surface(&attrs_surface(body, &c.attrs), core)
        }
        TraitItem::Type(t) => {
            let st = after_attrs(body, &t.attrs, node_start(ti));
            join_surface(
                &attrs_surface(body, &t.attrs),
                collapse(slice(body, st, node_end(ti))),
            )
        }
        other => collapse(slice(body, node_start(other), node_end(other))),
    }
}

fn impl_item_surface(body: &str, ii: &ImplItem) -> String {
    match ii {
        ImplItem::Fn(f) => {
            let st = after_attrs(body, &f.attrs, node_start(ii));
            let core = format!("{};", collapse(slice(body, st, node_end(&f.sig))));
            join_surface(&attrs_surface(body, &f.attrs), core)
        }
        ImplItem::Const(c) => {
            let st = after_attrs(body, &c.attrs, node_start(ii));
            let core = format!("{};", collapse(slice(body, st, node_end(&c.ty))));
            join_surface(&attrs_surface(body, &c.attrs), core)
        }
        ImplItem::Type(t) => {
            let st = after_attrs(body, &t.attrs, node_start(ii));
            join_surface(
                &attrs_surface(body, &t.attrs),
                collapse(slice(body, st, node_end(ii))),
            )
        }
        ImplItem::Macro(m) => {
            let st = after_attrs(body, &m.attrs, node_start(ii));
            join_surface(
                &attrs_surface(body, &m.attrs),
                collapse(slice(body, st, node_end(ii))),
            )
        }
        other => collapse(slice(body, node_start(other), node_end(other))),
    }
}

pub(crate) fn impl_member_info(item: &ImplItem) -> Option<(ItemInfo, &[Attribute])> {
    let (kind, namespace, name, visibility, attrs) = match item {
        ImplItem::Fn(f) => (
            "function",
            "value",
            f.sig.ident.to_string(),
            vis_str(&f.vis),
            &f.attrs,
        ),
        ImplItem::Const(c) => (
            "const",
            "value",
            c.ident.to_string(),
            vis_str(&c.vis),
            &c.attrs,
        ),
        ImplItem::Type(t) => (
            "type_alias",
            "type",
            t.ident.to_string(),
            vis_str(&t.vis),
            &t.attrs,
        ),
        ImplItem::Macro(m) => (
            "macro_call",
            "item",
            m.mac.path.segments.last()?.ident.to_string(),
            "private".into(),
            &m.attrs,
        ),
        _ => return None,
    };
    Some((
        ItemInfo {
            kind,
            namespace,
            name,
            visibility,
        },
        attrs,
    ))
}

/// Associated item byte ranges relative to the stored parent body.
pub(crate) fn extract_impl_members(body: &str) -> Vec<ImplMember> {
    let Ok(Item::Impl(imp)) = parse_single_item(body) else {
        return Vec::new();
    };
    imp.items
        .iter()
        .filter_map(|item| {
            let (info, attrs) = impl_member_info(item)?;
            Some(ImplMember {
                info,
                range: node_start(item)..node_end(item),
                doc: doc_of(attrs),
                surface: impl_member_surface(body, item),
            })
        })
        .collect()
}

/// The member structure of an `impl` body for [`sace_host::cut_children`] /
/// [`sace_host::place_children`]: the region between its braces and the byte ranges of its OWN
/// associated items (the ones [`impl_member_info`] does not extract as child symbols). `None`
/// when `body` is not exactly one `impl` item.
pub(crate) fn impl_member_layout(body: &str) -> Option<sace_host::MemberLayout> {
    let Ok(Item::Impl(imp)) = parse_single_item(body) else {
        return None;
    };
    let open = imp.brace_token.span.open().byte_range().end;
    let close = imp.brace_token.span.close().byte_range().start;
    Some(sace_host::MemberLayout {
        region: open..close.max(open),
        own: imp
            .items
            .iter()
            .filter(|item| impl_member_info(item).is_none())
            .map(|item| node_start(item)..node_end(item))
            .collect(),
    })
}

pub(crate) fn impl_member_surface(body: &str, item: &ImplItem) -> String {
    crate::bridges::with_impl_lines(impl_item_surface(body, item), item)
}

fn item_attrs(item: &Item) -> &[Attribute] {
    match item {
        Item::Const(i) => &i.attrs,
        Item::Enum(i) => &i.attrs,
        Item::ExternCrate(i) => &i.attrs,
        Item::Fn(i) => &i.attrs,
        Item::ForeignMod(i) => &i.attrs,
        Item::Impl(i) => &i.attrs,
        Item::Macro(i) => &i.attrs,
        Item::Mod(i) => &i.attrs,
        Item::Static(i) => &i.attrs,
        Item::Struct(i) => &i.attrs,
        Item::Trait(i) => &i.attrs,
        Item::TraitAlias(i) => &i.attrs,
        Item::Type(i) => &i.attrs,
        Item::Union(i) => &i.attrs,
        Item::Use(i) => &i.attrs,
        _ => &[],
    }
}

/// The syntactic contract of an item (whitespace-normalized source, bodies stripped):
/// `fn` → signature; `struct`/`enum`/`union`/`type` → full definition; `trait`/`impl` → header +
/// member signatures; `const`/`static` → `NAME: Type`; inline `mod` → header only.
pub(crate) fn item_surface(body: &str, item: &Item) -> String {
    let attrs = item_attrs(item);
    let st = after_attrs(body, attrs, node_start(item));
    let end = node_end(item);
    let core = match item {
        Item::Fn(f) => format!("{};", collapse(slice(body, st, node_end(&f.sig)))),
        Item::Const(c) => format!("{};", collapse(slice(body, st, node_end(&c.ty)))),
        Item::Static(s) => format!("{};", collapse(slice(body, st, node_end(&s.ty)))),
        Item::Trait(t) => {
            let open = span_range(t.brace_token.span.open(), 0).0;
            let members: Vec<String> = t
                .items
                .iter()
                .map(|ti| trait_item_surface(body, ti))
                .collect();
            format!(
                "{} {{ {} }}",
                collapse(slice(body, st, open)),
                members.join(" ")
            )
        }
        Item::Impl(i) => {
            let open = span_range(i.brace_token.span.open(), 0).0;
            let members: Vec<String> = i
                .items
                .iter()
                .map(|ii| impl_item_surface(body, ii))
                .collect();
            format!(
                "{} {{ {} }}",
                collapse(slice(body, st, open)),
                members.join(" ")
            )
        }
        Item::Mod(m) => match &m.content {
            Some((brace, _)) => {
                let open = span_range(brace.span.open(), 0).0;
                format!("{} {{ .. }}", collapse(slice(body, st, open)))
            }
            None => collapse(slice(body, st, end)),
        },
        _ => collapse(slice(body, st, end)),
    };
    join_surface(&attrs_surface(body, attrs), core)
}

/// Contract surface of a symbol body: its [`item_surface`] plus its boundary lines (see
/// [`crate::bridges`]); the whitespace-collapsed body when the body is not exactly one item.
pub(crate) fn surface_for(body: &str) -> String {
    match parse_single_item(body) {
        Ok(item) => crate::bridges::with_lines(item_surface(body, &item), &item),
        Err(_) => collapse(body),
    }
}

/// Clean prose of an item's doc attributes (`/// …`, `/** … */`, `#[doc = "…"]`, and the inner
/// `//!` docs of an inline module): one line per source line, the common indentation and the
/// `*` decoration of block comments removed, surrounding blank lines trimmed. Non-literal docs
/// (`#[doc = include_str!(..)]`, `#[doc(hidden)]`) are skipped.
pub(crate) fn doc_of(attrs: &[Attribute]) -> String {
    let mut lines: Vec<String> = Vec::new();
    for a in attrs {
        if !a.path().is_ident("doc") {
            continue;
        }
        let syn::Meta::NameValue(nv) = &a.meta else {
            continue;
        };
        let syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Str(s),
            ..
        }) = &nv.value
        else {
            continue;
        };
        let value = s.value();
        let block: Vec<&str> = value.split('\n').collect();
        // `/**` continuation lines usually start with ` * `: strip that decoration.
        let starred = block.len() > 1
            && block[1..]
                .iter()
                .filter(|l| !l.trim().is_empty())
                .all(|l| l.trim_start().starts_with('*'));
        for (i, l) in block.iter().enumerate() {
            let l: &str = match l.trim_start().strip_prefix('*') {
                Some(rest) if starred && i > 0 => rest,
                _ => l,
            };
            lines.push(l.trim_end().to_string());
        }
    }
    let lead = |l: &str| l.len() - l.trim_start_matches([' ', '\t']).len();
    let indent = lines
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| lead(l))
        .min()
        .unwrap_or(0);
    let lines: Vec<&str> = lines
        .iter()
        .map(|l| {
            if l.trim().is_empty() {
                ""
            } else {
                &l[indent..]
            }
        })
        .collect();
    lines.join("\n").trim_matches('\n').trim_end().to_string()
}

/// [`doc_of`] a symbol body (empty when the body is not exactly one item).
pub(crate) fn doc_for(body: &str) -> String {
    parse_single_item(body)
        .map(|item| doc_of(item_attrs(&item)))
        .unwrap_or_default()
}
