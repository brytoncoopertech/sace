//! The SACE wire types the Rust adapter works on: [`sace_model`]'s own types, used directly (no
//! JSON round trip and no duplicated definitions), plus the projection-order helpers the
//! adapter needs over a [`Snapshot`].

pub(crate) use sace_model::{
    Container, Contract, DepOrderEntry, DependencyEdge, Diagnostic, EdgeKind, ProjectedContainer,
    Snapshot, SymbolMapEntry, SymbolVersion, sha256_hex,
};
use std::collections::BTreeMap;

/// Projection-order views of a [`Snapshot`]'s live Rust symbols.
pub(crate) trait SnapshotExt {
    /// Live symbols of `container_id`, in projection order `(order_rank, symbol_id)`. Uses
    /// `container_id` rather than `Container::members` because the engine's overlay adds newly
    /// staged symbols without touching `members`.
    fn container_symbols(&self, container_id: &str) -> Vec<&SymbolVersion>;

    /// [`SnapshotExt::container_symbols`] for EVERY container at once, in one `O(S log S)`
    /// pass. Callers that visit many containers must use this: calling `container_symbols` per
    /// container scans every symbol each time (`O(C × S)`).
    fn symbols_by_container(&self) -> BTreeMap<&str, Vec<&SymbolVersion>>;
}

impl SnapshotExt for Snapshot {
    fn container_symbols(&self, container_id: &str) -> Vec<&SymbolVersion> {
        let mut out: Vec<&SymbolVersion> = self
            .symbols
            .values()
            .filter(|sv| sv.alive && sv.container_id == container_id)
            .collect();
        out.sort_by(|a, b| (a.order_rank, &a.symbol_id).cmp(&(b.order_rank, &b.symbol_id)));
        out
    }

    fn symbols_by_container(&self) -> BTreeMap<&str, Vec<&SymbolVersion>> {
        let mut out: BTreeMap<&str, Vec<&SymbolVersion>> = BTreeMap::new();
        for sv in self.symbols.values().filter(|sv| sv.alive) {
            out.entry(sv.container_id.as_str()).or_default().push(sv);
        }
        for syms in out.values_mut() {
            syms.sort_by(|a, b| (a.order_rank, &a.symbol_id).cmp(&(b.order_rank, &b.symbol_id)));
        }
        out
    }
}
