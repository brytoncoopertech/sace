// -*- mode: Bluespec; -*-

/// SACE Model 38: pinned-base SQLite HEAD index lifecycle & overlay reuse (#284 item 3).
///
/// Implementation: `crates/sace-store-sqlite/src/lib.rs` (`commit_delta_in_tx`,
/// `prune_head_indexes_in_tx`, `unpin`, `narrow_pin`), `crates/sace-store-sqlite/src/durable_tx.rs`
/// (`delete_active_tx`, `reap_expired_txs`) and the `CommitPins` the engine / server pass with a
/// landing commit (`crates/sace-engine/src/store.rs`). Unbounded proof:
/// `proofs/SACE/PinnedIndexes.lean`. DST: `crates/sace-sim/tests/it/pinned_overlays_dst.rs`.
///
/// HEAD indexes are materialized (`head_refs_synced`: key -> snapshot, complete rows) or overlays
/// (`head_overlays`: own rows for the masked symbols over a materialized base). A read of a
/// snapshot uses its index when it has one (`head_idx`); otherwise the exact delta-chain fallback.
///
/// A commit on ref `r` moves `r` from `P` to a new snapshot `N` ONE atomic step: it releases the
/// committing tx's own pin, then keeps the indexes coherent:
///   - `P` materialized under `k`, `main` not left at `P`: `k` advances in place to `N`. Every
///     overlay over `k` first adopts the pre-image of the written symbol. If another ref stays at
///     `P`, or a pin other than the committer's holds `P` and no overlay serves it yet, ONE
///     overlay for `P` over `k` is registered BEFORE that adoption (so it holds the pre-images).
///   - `P` materialized under `k`, `main` left at `P` (a branch diverges): `N` gets an overlay.
///   - `P` served by overlay `o`: `o` moves to `N` unless another ref or a foreign pin stays at
///     `P`, in which case `N` gets a copy of `o` plus the write.
/// Every step that moves a ref or removes a pin then prunes: overlays survive only at ref HEADs
/// or pinned snapshots (a pin-only overlay above the size `BUDGET` is dropped instead: reads take
/// the exact fallback; a pin never costs a full copy), one index per snapshot, over a live base;
/// a materialized index survives at a ref HEAD, a pinned snapshot, or as a live overlay's base.
///
/// A commit can lose its CAS (another writer moved the ref): the whole SQLite transaction rolls
/// back, so the committer's pin (released inside it) is kept.
module pinned_indexes {
  // Planted-bug switches. All false in `pinned_indexes_real`.
  const BUG_NO_PIN_OVERLAY: bool          // a foreign pin never gets an overlay (pre-#284)
  const BUG_PIN_OVERLAY_AFTER_DELTA: bool // pin overlay registered after the base advanced
  const BUG_OWN_PIN_COUNTS: bool          // the committer's own pin is not excluded / released
  const BUG_RELEASE_BEFORE_CAS: bool      // pin released outside the commit's transaction
  const BUG_PRUNE_IGNORES_PINS: bool      // prune keeps only ref HEADs (pre-#284)
  const BUG_NO_PRUNE_ON_UNPIN: bool       // unpin / narrow_pin / lease release never prune

  pure val NONE = -1
  pure val MAIN = "main"
  pure val Refs = Set("main", "b")
  pure val Txs = Set("t1", "t2")
  pure val Leases = Set("l1")
  pure val Pins = Txs.union(Leases)
  pure val Syms = Set(0, 1)
  pure val MaxSnap = 4                    // snapshots 0 .. MaxSnap - 1
  pure val Snaps = 0.to(MaxSnap - 1)
  pure val Keys = 0.to(1)                 // materialized index slots
  pure val Ovs = 0.to(2)                  // overlay slots
  pure val BUDGET = 1                     // a pin-only overlay with more rows is dropped

  type Row = int -> int                   // symbol -> value
  type Idx = {
    matSnap: int -> int,                  // key -> snapshot (NONE: free)
    matRows: int -> Row,
    ovSnap: int -> int,                   // overlay -> snapshot (NONE: free)
    ovBase: int -> int,                   // overlay -> materialized key
    ovMask: int -> Set[int],              // symbols the overlay holds rows for
    ovRows: int -> Row,
  }

  var nextSnap: int                       // next snapshot id
  var truth: int -> Row                   // ground truth of every snapshot
  var refs: str -> int                    // ref -> HEAD snapshot (NONE: absent)
  var pins: str -> int                    // pin -> snapshot (NONE: released)
  var txOpen: str -> bool
  var txTarget: str -> str
  var idx: Idx
  var throwaway: int                      // ghost: overlays created and pruned in one commit
  var budgetDropped: Set[int]             // ghost: pinned snapshots whose overlay outgrew BUDGET

  pure val zeroRow: Row = Syms.mapBy(_ => 0)

  // ── Pure index operations ───────────────────────────────────────────────

  pure def minOf(s: Set[int]): int = s.fold(99, (a, b) => if (b < a) b else a)
  pure def freeOv(ix: Idx): int =
    if (Ovs.exists(o => ix.ovSnap.get(o) == NONE)) minOf(Ovs.filter(o => ix.ovSnap.get(o) == NONE))
    else NONE
  pure def freeKey(ix: Idx): int =
    if (Keys.exists(k => ix.matSnap.get(k) == NONE)) minOf(Keys.filter(k => ix.matSnap.get(k) == NONE))
    else NONE
  pure def matAt(ix: Idx, s: int): int =
    if (Keys.exists(k => ix.matSnap.get(k) == s)) minOf(Keys.filter(k => ix.matSnap.get(k) == s))
    else NONE
  pure def ovAt(ix: Idx, s: int): int =
    if (Ovs.exists(o => ix.ovSnap.get(o) == s)) minOf(Ovs.filter(o => ix.ovSnap.get(o) == s))
    else NONE
  pure def indexed(ix: Idx, s: int): bool = matAt(ix, s) != NONE or ovAt(ix, s) != NONE

  /// What overlay `o` answers for `sym`: its own row when masked, else its base's.
  pure def ovRead(ix: Idx, o: int, sym: int): int =
    if (ix.ovMask.get(o).contains(sym)) ix.ovRows.get(o).get(sym)
    else ix.matRows.get(ix.ovBase.get(o)).get(sym)

  pure def setOv(ix: Idx, o: int, snap: int, base: int, mask: Set[int], rows: Row): Idx =
    { ...ix, ovSnap: ix.ovSnap.set(o, snap), ovBase: ix.ovBase.set(o, base),
      ovMask: ix.ovMask.set(o, mask), ovRows: ix.ovRows.set(o, rows) }

  pure def freeOvSlot(ix: Idx, o: int): Idx = setOv(ix, o, NONE, NONE, Set(), zeroRow)

  /// Every overlay over `k` adopts the pre-image of `sym` (`rebase_overlays_in_tx`).
  pure def rebaseOverlays(ix: Idx, k: int, sym: int): Idx =
    { ...ix,
      ovMask: Ovs.mapBy(o =>
        if (ix.ovSnap.get(o) != NONE and ix.ovBase.get(o) == k) ix.ovMask.get(o).union(Set(sym))
        else ix.ovMask.get(o)),
      ovRows: Ovs.mapBy(o =>
        if (ix.ovSnap.get(o) != NONE and ix.ovBase.get(o) == k and not(ix.ovMask.get(o).contains(sym)))
          ix.ovRows.get(o).set(sym, ix.matRows.get(k).get(sym))
        else ix.ovRows.get(o)) }

  /// `prune_head_indexes_in_tx`.
  pure def wantedOv(ix: Idx, o: int, heads: Set[int], pinned: Set[int]): bool = {
    val s = ix.ovSnap.get(o)
    and {
      s != NONE,
      ix.matSnap.get(ix.ovBase.get(o)) != NONE,
      matAt(ix, s) == NONE,
      heads.contains(s) or (pinned.contains(s) and ix.ovMask.get(o).size() <= BUDGET),
    }
  }
  pure def prune(ix: Idx, heads: Set[int], pins0: Set[int], ignorePins: bool): Idx = {
    val pinned = if (ignorePins) Set() else pins0
    val keptOv = Ovs.filter(o => wantedOv(ix, o, heads, pinned) and
      Ovs.forall(o2 => o2 < o implies not(wantedOv(ix, o2, heads, pinned) and ix.ovSnap.get(o2) == ix.ovSnap.get(o))))
    val bases = keptOv.map(o => ix.ovBase.get(o))
    val keptMat = Keys.filter(k => ix.matSnap.get(k) != NONE and
      (heads.contains(ix.matSnap.get(k)) or pinned.contains(ix.matSnap.get(k)) or bases.contains(k)))
    { matSnap: Keys.mapBy(k => if (keptMat.contains(k)) ix.matSnap.get(k) else NONE),
      matRows: Keys.mapBy(k => if (keptMat.contains(k)) ix.matRows.get(k) else zeroRow),
      ovSnap: Ovs.mapBy(o => if (keptOv.contains(o)) ix.ovSnap.get(o) else NONE),
      ovBase: Ovs.mapBy(o => if (keptOv.contains(o)) ix.ovBase.get(o) else NONE),
      ovMask: Ovs.mapBy(o => if (keptOv.contains(o)) ix.ovMask.get(o) else Set()),
      ovRows: Ovs.mapBy(o => if (keptOv.contains(o)) ix.ovRows.get(o) else zeroRow) }
  }

  /// Pinned non-HEAD snapshots whose overlay (above `BUDGET` rows) `ix -> final` dropped.
  pure def lostToBudget(ix: Idx, final: Idx, heads: Set[int], pinned: Set[int]): Set[int] =
    pinned.filter(s => and {
      not(heads.contains(s)),
      ovAt(ix, s) != NONE,
      ix.ovMask.get(ovAt(ix, s)).size() > BUDGET,
      not(indexed(final, s)),
    })

  // ── State helpers ───────────────────────────────────────────────────────

  def heads(rs: str -> int): Set[int] = Refs.filter(r => rs.get(r) != NONE).map(r => rs.get(r))
  def pinnedSet(ps: str -> int): Set[int] = Pins.filter(p => ps.get(p) != NONE).map(p => ps.get(p))

  // ── Actions ─────────────────────────────────────────────────────────────

  action init = all {
    nextSnap' = 1,
    truth' = Snaps.mapBy(_ => zeroRow),
    refs' = Refs.mapBy(r => if (r == MAIN) 0 else NONE),
    pins' = Pins.mapBy(_ => NONE),
    txOpen' = Txs.mapBy(_ => false),
    txTarget' = Txs.mapBy(_ => MAIN),
    idx' = { matSnap: Keys.mapBy(k => if (k == 0) 0 else NONE),
             matRows: Keys.mapBy(_ => zeroRow),
             ovSnap: Ovs.mapBy(_ => NONE), ovBase: Ovs.mapBy(_ => NONE),
             ovMask: Ovs.mapBy(_ => Set()), ovRows: Ovs.mapBy(_ => zeroRow) },
    throwaway' = 0,
    budgetDropped' = Set(),
  }

  action keepGhosts = all { throwaway' = throwaway, budgetDropped' = budgetDropped }

  /// `idx' = prune(ix)` for the refs / pins of the next state, recording budget drops.
  action reindex(ix: Idx, refs2: str -> int, pins2: str -> int): bool = {
    val final = prune(ix, heads(refs2), pinnedSet(pins2), BUG_PRUNE_IGNORES_PINS)
    all {
      idx' = final,
      throwaway' = throwaway,
      budgetDropped' = budgetDropped.union(lostToBudget(ix, final, heads(refs2), pinnedSet(pins2))),
    }
  }

  /// `begin_tx`: pin the target ref's HEAD.
  action begin(t: str, r: str): bool = all {
    not(txOpen.get(t)),
    refs.get(r) != NONE,
    txOpen' = txOpen.set(t, true),
    txTarget' = txTarget.set(t, r),
    pins' = pins.set(t, refs.get(r)),
    nextSnap' = nextSnap, truth' = truth, refs' = refs, idx' = idx, keepGhosts,
  }

  /// A pin goes (`abort` -> `unpin`, `rebase_tx` -> `narrow_pin`, `delete_active_tx`,
  /// `reap_expired_txs`) and the indexes it alone kept alive with it.
  action releasePin(ps: str -> int, open: str -> bool): bool = all {
    pins' = ps,
    txOpen' = open,
    if (BUG_NO_PRUNE_ON_UNPIN) all { idx' = idx, keepGhosts } else reindex(idx, refs, ps),
    nextSnap' = nextSnap, truth' = truth, refs' = refs, txTarget' = txTarget,
  }

  action abort(t: str): bool = all {
    txOpen.get(t),
    releasePin(pins.set(t, NONE), txOpen.set(t, false)),
  }

  action rebase(t: str): bool = all {
    txOpen.get(t),
    refs.get(txTarget.get(t)) != NONE,
    releasePin(pins.set(t, refs.get(txTarget.get(t))), txOpen),
  }

  action leaseAcquire(l: str, r: str): bool = all {
    pins.get(l) == NONE,
    refs.get(r) != NONE,
    pins' = pins.set(l, refs.get(r)),
    nextSnap' = nextSnap, truth' = truth, refs' = refs, txOpen' = txOpen, txTarget' = txTarget,
    idx' = idx, keepGhosts,
  }

  action leaseRelease(l: str): bool = all {
    pins.get(l) != NONE,
    releasePin(pins.set(l, NONE), txOpen),
  }

  /// `create_branch`: `b` shares `main`'s HEAD index in O(1).
  action createBranch: bool = all {
    refs.get("b") == NONE,
    refs' = refs.set("b", refs.get(MAIN)),
    nextSnap' = nextSnap, truth' = truth, pins' = pins, txOpen' = txOpen, txTarget' = txTarget,
    idx' = idx, keepGhosts,
  }

  /// Guarded `delete_ref`: no open tx targets `b`.
  action deleteBranch: bool = all {
    refs.get("b") != NONE,
    Txs.forall(t => not(txOpen.get(t) and txTarget.get(t) == "b")),
    val refs2 = refs.set("b", NONE)
    all { refs' = refs2, reindex(idx, refs2, pins) },
    nextSnap' = nextSnap, truth' = truth, pins' = pins, txOpen' = txOpen, txTarget' = txTarget,
  }

  /// `gc_sweep` step 0: one index per live snapshot.
  action gcSweep: bool = all {
    reindex(idx, refs, pins),
    nextSnap' = nextSnap, truth' = truth, refs' = refs, pins' = pins, txOpen' = txOpen,
    txTarget' = txTarget,
  }

  /// A commit that loses its CAS: the SQLite transaction rolls back (the pin release with it).
  action commitFails(t: str): bool = all {
    txOpen.get(t),
    val ps = if (BUG_RELEASE_BEFORE_CAS) pins.set(t, NONE) else pins
    all {
      pins' = ps,
      if (BUG_RELEASE_BEFORE_CAS) reindex(idx, refs, ps) else all { idx' = idx, keepGhosts },
    },
    nextSnap' = nextSnap, truth' = truth, refs' = refs, txOpen' = txOpen, txTarget' = txTarget,
  }

  /// Tx `t` lands `sym := N` on its target ref (`commit_delta_in_tx`, one transaction).
  action commitLands(t: str, sym: int): bool = {
    val r = txTarget.get(t)
    val P = refs.get(r)
    val N = nextSnap
    val newRow = truth.get(P).set(sym, N)
    val refs2 = refs.set(r, N)
    // The committer's own pin goes inside the same transaction (or, buggy, after it).
    val pins2 = pins.set(t, NONE)
    val maintenancePins = if (BUG_OWN_PIN_COUNTS) pins else pins2
    val leftBehind = Refs.exists(r2 => r2 != r and refs.get(r2) == P)
    val mainLeft = r != MAIN and refs.get(MAIN) == P
    val foreignPin = Pins.exists(p => maintenancePins.get(p) == P)
    val k = matAt(idx, P)
    val o = ovAt(idx, P)
    val fo = freeOv(idx)
    // Case 1: materialized parent advances in place.
    val needPinOv = not(leftBehind) and foreignPin and o == NONE and not(BUG_NO_PIN_OVERLAY)
    val needOv1 = leftBehind or needPinOv
    val pre1 = if (needOv1 and not(needPinOv and BUG_PIN_OVERLAY_AFTER_DELTA))
                 setOv(idx, fo, P, k, Set(), zeroRow) else idx
    val reb1 = rebaseOverlays(pre1, k, sym)
    val adv1 = { ...reb1, matSnap: reb1.matSnap.set(k, N),
                 matRows: reb1.matRows.set(k, reb1.matRows.get(k).set(sym, N)) }
    val case1 = if (needOv1 and needPinOv and BUG_PIN_OVERLAY_AFTER_DELTA)
                  setOv(adv1, fo, P, k, Set(), zeroRow) else adv1
    // Case 2: a branch diverges from `main`: N gets an O(k) overlay.
    val case2 = setOv(idx, fo, N, k, Set(sym), zeroRow.set(sym, N))
    // Case 3: the parent's overlay moves along, or is copied when someone stays at P.
    val stay3 = leftBehind or foreignPin
    val case3 = if (stay3)
                  setOv(idx, fo, N, idx.ovBase.get(o), idx.ovMask.get(o).union(Set(sym)),
                        idx.ovRows.get(o).set(sym, N))
                else setOv(idx, o, N, idx.ovBase.get(o), idx.ovMask.get(o).union(Set(sym)),
                           idx.ovRows.get(o).set(sym, N))
    // Case 4: no index at P (only after a budget drop): materialize N.
    val fk = freeKey(idx)
    val case4 = { ...idx, matSnap: idx.matSnap.set(fk, N), matRows: idx.matRows.set(fk, newRow) }
    val slotsOk =
      if (k != NONE and not(mainLeft)) (needOv1 implies fo != NONE)
      else if (k != NONE) fo != NONE
      else if (o != NONE) (stay3 implies fo != NONE)
      else fk != NONE
    val maintained =
      if (k != NONE and not(mainLeft)) case1
      else if (k != NONE) case2
      else if (o != NONE) case3
      else case4
    val pinned2 = pinnedSet(pins2)
    val heads2 = heads(refs2)
    val final = prune(maintained, heads2, pinned2, BUG_PRUNE_IGNORES_PINS)
    // A pin overlay for P that the same step's prune drops was built for nothing.
    val wasted = k != NONE and not(mainLeft) and needPinOv and not(indexed(final, P))
    // Pinned snapshots that only lost their overlay to the size budget.
    val dropped = lostToBudget(maintained, final, heads2, pinned2)
    all {
      txOpen.get(t),
      P != NONE,
      nextSnap < MaxSnap,
      slotsOk,
      nextSnap' = nextSnap + 1,
      truth' = truth.set(N, newRow),
      refs' = refs2,
      pins' = pins2,
      txOpen' = txOpen.set(t, false),
      txTarget' = txTarget,
      idx' = final,
      throwaway' = if (wasted) throwaway + 1 else throwaway,
      budgetDropped' = budgetDropped.union(dropped),
    }
  }

  action step = any {
    nondet t = Txs.oneOf()
    nondet r = Refs.oneOf()
    nondet l = Leases.oneOf()
    nondet sym = Syms.oneOf()
    any {
      begin(t, r), abort(t), rebase(t), commitFails(t), commitLands(t, sym),
      leaseAcquire(l, r), leaseRelease(l),
    },
    createBranch,
    deleteBranch,
    gcSweep,
  }

  // ── Invariants ──────────────────────────────────────────────────────────

  val liveSnaps: Set[int] = heads(refs).union(pinnedSet(pins))

  /// Every surviving overlay points to a live materialized base.
  val overlayBaseLive: bool =
    Ovs.forall(o => idx.ovSnap.get(o) != NONE implies idx.matSnap.get(idx.ovBase.get(o)) != NONE)

  /// No overlay outlives the last ref HEAD / pin at its snapshot (no orphaned pin overlays), and
  /// no materialized index outlives its HEAD, pin and overlays.
  val noOrphanIndex: bool = and {
    Ovs.forall(o => idx.ovSnap.get(o) != NONE implies liveSnaps.contains(idx.ovSnap.get(o))),
    Keys.forall(k => idx.matSnap.get(k) != NONE implies
      (liveSnaps.contains(idx.matSnap.get(k)) or
       Ovs.exists(o => idx.ovSnap.get(o) != NONE and idx.ovBase.get(o) == k))),
  }

  /// One index per snapshot.
  val oneIndexPerSnapshot: bool = and {
    Keys.forall(k => Keys.forall(k2 => (k != k2 and idx.matSnap.get(k) != NONE) implies
      idx.matSnap.get(k) != idx.matSnap.get(k2))),
    Ovs.forall(o => Ovs.forall(o2 => (o != o2 and idx.ovSnap.get(o) != NONE) implies
      idx.ovSnap.get(o) != idx.ovSnap.get(o2))),
    Ovs.forall(o => idx.ovSnap.get(o) != NONE implies matAt(idx, idx.ovSnap.get(o)) == NONE),
  }

  /// Every index answers reads exactly like its snapshot's ground truth.
  val readsExact: bool = and {
    Keys.forall(k => idx.matSnap.get(k) != NONE implies
      Syms.forall(s => idx.matRows.get(k).get(s) == truth.get(idx.matSnap.get(k)).get(s))),
    Ovs.forall(o => idx.ovSnap.get(o) != NONE implies
      Syms.forall(s => ovRead(idx, o, s) == truth.get(idx.ovSnap.get(o)).get(s))),
  }

  /// A failed / aborted-by-CAS commit never loses the committer's pin.
  val failedCommitKeepsPin: bool = Txs.forall(t => txOpen.get(t) implies pins.get(t) != NONE)

  /// Sequential single-agent commits create 0 throwaway overlays.
  val noThrowawayOverlay: bool = throwaway == 0

  /// Every ref HEAD and pinned snapshot stays indexed (a pinned base only loses its overlay to
  /// the size budget, and then reads take the exact fallback).
  val pinnedIndexed: bool = liveSnaps.forall(s =>
    indexed(idx, s) or (not(heads(refs).contains(s)) and budgetDropped.contains(s)))

  val invAll: bool = and {
    overlayBaseLive, noOrphanIndex, oneIndexPerSnapshot, readsExact,
    failedCommitKeepsPin, noThrowawayOverlay, pinnedIndexed,
  }

  // ── Reachability witnesses ──────────────────────────────────────────────

  /// Two pins share ONE overlay of a snapshot no ref is at.
  val obsSharedPinOverlay: bool = Ovs.exists(o => idx.ovSnap.get(o) != NONE and
    not(heads(refs).contains(idx.ovSnap.get(o))) and
    Pins.exists(p => Pins.exists(p2 => p != p2 and pins.get(p) == idx.ovSnap.get(o)
                                       and pins.get(p2) == idx.ovSnap.get(o))))
  /// A pinned base that `main` advanced past twice is still indexed by its overlay.
  val obsPinnedBaseIndexedAfterTwoCommits: bool = Pins.exists(p => pins.get(p) != NONE and
    refs.get(MAIN) >= pins.get(p) + 2 and ovAt(idx, pins.get(p)) != NONE)
  /// A pin-only overlay outgrew the budget and was dropped.
  val obsBudgetDrop: bool = budgetDropped != Set()
  /// Three commits landed with no overlay ever needed (single-agent sequential commits).
  val obsSequentialNoOverlay: bool = nextSnap == MaxSnap and Ovs.forall(o => idx.ovSnap.get(o) == NONE)
}

module pinned_indexes_real {
  import pinned_indexes(BUG_NO_PIN_OVERLAY = false, BUG_PIN_OVERLAY_AFTER_DELTA = false,
    BUG_OWN_PIN_COUNTS = false, BUG_RELEASE_BEFORE_CAS = false, BUG_PRUNE_IGNORES_PINS = false,
    BUG_NO_PRUNE_ON_UNPIN = false).*
}

module pinned_indexes_bug_no_pin_overlay {
  import pinned_indexes(BUG_NO_PIN_OVERLAY = true, BUG_PIN_OVERLAY_AFTER_DELTA = false,
    BUG_OWN_PIN_COUNTS = false, BUG_RELEASE_BEFORE_CAS = false, BUG_PRUNE_IGNORES_PINS = false,
    BUG_NO_PRUNE_ON_UNPIN = false).*
}

module pinned_indexes_bug_pin_overlay_after_delta {
  import pinned_indexes(BUG_NO_PIN_OVERLAY = false, BUG_PIN_OVERLAY_AFTER_DELTA = true,
    BUG_OWN_PIN_COUNTS = false, BUG_RELEASE_BEFORE_CAS = false, BUG_PRUNE_IGNORES_PINS = false,
    BUG_NO_PRUNE_ON_UNPIN = false).*
}

module pinned_indexes_bug_own_pin_counts {
  import pinned_indexes(BUG_NO_PIN_OVERLAY = false, BUG_PIN_OVERLAY_AFTER_DELTA = false,
    BUG_OWN_PIN_COUNTS = true, BUG_RELEASE_BEFORE_CAS = false, BUG_PRUNE_IGNORES_PINS = false,
    BUG_NO_PRUNE_ON_UNPIN = false).*
}

module pinned_indexes_bug_release_before_cas {
  import pinned_indexes(BUG_NO_PIN_OVERLAY = false, BUG_PIN_OVERLAY_AFTER_DELTA = false,
    BUG_OWN_PIN_COUNTS = false, BUG_RELEASE_BEFORE_CAS = true, BUG_PRUNE_IGNORES_PINS = false,
    BUG_NO_PRUNE_ON_UNPIN = false).*
}

module pinned_indexes_bug_prune_ignores_pins {
  import pinned_indexes(BUG_NO_PIN_OVERLAY = false, BUG_PIN_OVERLAY_AFTER_DELTA = false,
    BUG_OWN_PIN_COUNTS = false, BUG_RELEASE_BEFORE_CAS = false, BUG_PRUNE_IGNORES_PINS = true,
    BUG_NO_PRUNE_ON_UNPIN = false).*
}

module pinned_indexes_bug_no_prune_on_unpin {
  import pinned_indexes(BUG_NO_PIN_OVERLAY = false, BUG_PIN_OVERLAY_AFTER_DELTA = false,
    BUG_OWN_PIN_COUNTS = false, BUG_RELEASE_BEFORE_CAS = false, BUG_PRUNE_IGNORES_PINS = false,
    BUG_NO_PRUNE_ON_UNPIN = true).*
}
