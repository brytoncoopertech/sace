/-!
# SACE Proof 38: Pinned-Base HEAD Index Lifecycle & Overlay Reuse (Unbounded) (#284)

Mirrors `models/pinned_indexes.qnt` (implementation: `crates/sace-store-sqlite/src/lib.rs`
`commit_delta_in_tx` / `prune_head_indexes_in_tx` / `unpin` / `narrow_pin`,
`crates/sace-store-sqlite/src/durable_tx.rs` `delete_active_tx` / `reap_expired_txs`, and the
`CommitPins` a landing commit carries) for ANY number of snapshots, index keys, overlay slots,
symbols, pins and refs, and ANY unbounded interleaving of: tx begin / abort / rebase, durable
lease acquire / release, branch create / delete, commits that land (each of the four index
maintenance cases) or lose their CAS, budget drops of pin-only overlays, and `gc_sweep`.

A HEAD index is materialized (`matSnap k = some s`, complete rows `matRows k`) or an overlay
(`ovSnap o = some s`: its own rows where `ovMask` is set, else its base `ovBase o`'s rows).
A landing commit of `x := v` on ref `r` from `P` to a fresh `N` releases the committer's own pin
in the same step, then:
- `advance`: `P` materialized under `k`: ONE overlay for `P` over `k` is registered first when
  another ref stays at `P`, or a foreign pin holds `P` and no overlay serves it yet; every overlay
  over `k` adopts the pre-image of `x`; then `k` advances in place to `N`;
- `diverge`: `P` materialized under `k`: `N` gets a fresh overlay over `k`;
- `moveOv`: `P` served by overlay `o` that nobody (ref or foreign pin) stays on: `o` moves to `N`;
- `copyOv`: `P` served by overlay `o`: `N` gets a fresh copy of `o` plus the write.
Every pin removal, ref move and sweep ends with `prune`: an overlay survives iff its snapshot is
a ref HEAD or pinned and its base is present; a materialized index survives iff its snapshot is a
ref HEAD or pinned, or a surviving overlay is layered on it.

Proved for every reachable state (`reachable_inv`):
- `overlay_base_live`: every surviving overlay points to a live materialized base;
- `no_orphan_overlay`: no overlay outlives the last ref HEAD / pin at its snapshot;
- `reads_exact`: every index answers reads exactly like its snapshot's ground truth;
- `failed_commit_keeps_pin`: an open tx (one whose commit failed included) keeps its pin;
- `no_throwaway_overlay`: a commit never builds an overlay its own step discards (so sequential
  single-agent commits, whose own pin is released atomically, build none);
- `live_indexed`: every ref HEAD is indexed, and every pinned snapshot is indexed unless a
  pin-only overlay was dropped for size (its reads then take the exact delta-chain fallback).
-/

namespace SACE.PinnedIndexes

open Classical

set_option linter.unusedSectionVars false

noncomputable section

/-- Point update of a function. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by
  simp [upd]

@[simp] theorem upd_ne {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β)
    (h : x ≠ a) : upd f a b x = f x := by
  simp [upd, h]

structure State (Snap Key Ov Sym Pin Ref : Type) where
  truth     : Snap → Sym → Nat      -- ground truth of every snapshot
  used      : Snap → Bool           -- snapshot ids ever handed out
  refs      : Ref → Option Snap
  pins      : Pin → Option Snap
  txOpen    : Pin → Bool
  matSnap   : Key → Option Snap
  matRows   : Key → Sym → Nat
  ovSnap    : Ov → Option Snap
  ovBase    : Ov → Key
  ovMask    : Ov → Sym → Bool
  ovRows    : Ov → Sym → Nat
  dropped   : Snap → Bool           -- ghost: pin-only overlay dropped for size
  throwaway : Nat                   -- ghost: overlays a commit built and discarded

variable {Snap Key Ov Sym Pin Ref : Type}
  [DecidableEq Snap] [DecidableEq Key] [DecidableEq Ov] [DecidableEq Sym] [DecidableEq Pin]
  [DecidableEq Ref]

abbrev S (Snap Key Ov Sym Pin Ref : Type) := State Snap Key Ov Sym Pin Ref

def isHead (st : S Snap Key Ov Sym Pin Ref) (s : Snap) : Prop := ∃ r, st.refs r = some s
def isPinned (st : S Snap Key Ov Sym Pin Ref) (s : Snap) : Prop := ∃ p, st.pins p = some s
def live (st : S Snap Key Ov Sym Pin Ref) (s : Snap) : Prop := isHead st s ∨ isPinned st s

/-- What overlay `o` answers for symbol `x`. -/
def ovRead (st : S Snap Key Ov Sym Pin Ref) (o : Ov) (x : Sym) : Nat :=
  if st.ovMask o x = true then st.ovRows o x else st.matRows (st.ovBase o) x

def indexed (st : S Snap Key Ov Sym Pin Ref) (s : Snap) : Prop :=
  (∃ k, st.matSnap k = some s) ∨ (∃ o, st.ovSnap o = some s)

def basePresent (st : S Snap Key Ov Sym Pin Ref) (o : Ov) : Prop :=
  ∃ s, st.matSnap (st.ovBase o) = some s

def keepOv (st : S Snap Key Ov Sym Pin Ref) (o : Ov) : Prop :=
  ∃ s, st.ovSnap o = some s ∧ live st s ∧ basePresent st o

def keepMat (st : S Snap Key Ov Sym Pin Ref) (k : Key) : Prop :=
  (∃ s, st.matSnap k = some s ∧ live st s) ∨ ∃ o, keepOv st o ∧ st.ovBase o = k

/-- `prune_head_indexes_in_tx` against the state's own refs and pins. -/
def prune (st : S Snap Key Ov Sym Pin Ref) : S Snap Key Ov Sym Pin Ref :=
  { st with
    ovSnap := fun o => if keepOv st o then st.ovSnap o else none,
    matSnap := fun k => if keepMat st k then st.matSnap k else none }

def State.init (s₀ : Snap) (main : Ref) (k₀ : Key) (row : Sym → Nat) :
    S Snap Key Ov Sym Pin Ref :=
  { truth := fun _ => row, used := fun s => decide (s = s₀),
    refs := fun r => if r = main then some s₀ else none,
    pins := fun _ => none, txOpen := fun _ => false,
    matSnap := fun k => if k = k₀ then some s₀ else none, matRows := fun _ => row,
    ovSnap := fun _ => none, ovBase := fun _ => k₀, ovMask := fun _ _ => false,
    ovRows := fun _ => row, dropped := fun _ => false, throwaway := 0 }

/-- Pre-image adoption (`rebase_overlays_in_tx`): every overlay over `k` masks `x`, keeping the
base's current row when it did not hold one yet. -/
def rebaseOverlays (st : S Snap Key Ov Sym Pin Ref) (k : Key) (x : Sym) :
    S Snap Key Ov Sym Pin Ref :=
  { st with
    ovMask := fun o y => if st.ovBase o = k ∧ y = x then true else st.ovMask o y,
    ovRows := fun o y =>
      if st.ovBase o = k ∧ y = x ∧ st.ovMask o y = false then st.matRows k y
      else st.ovRows o y }

/-- Register a fresh overlay `o` at `s` over `k` holding exactly the rows in `mask`. -/
def register (st : S Snap Key Ov Sym Pin Ref) (o : Ov) (s : Snap) (k : Key)
    (mask : Sym → Bool) (rows : Sym → Nat) : S Snap Key Ov Sym Pin Ref :=
  { st with ovSnap := upd st.ovSnap o (some s), ovBase := upd st.ovBase o k,
            ovMask := upd st.ovMask o mask, ovRows := upd st.ovRows o rows }

/-- The part of a landing commit before index maintenance: ref `r` moves to `N` (with its
ground truth), and the committer's own pin `t` is released in the SAME step. -/
def land (st : S Snap Key Ov Sym Pin Ref) (t : Pin) (r : Ref) (P N : Snap) (x : Sym) (v : Nat) :
    S Snap Key Ov Sym Pin Ref :=
  { st with truth := upd st.truth N (upd (st.truth P) x v), used := upd st.used N true,
            refs := upd st.refs r (some N), pins := upd st.pins t none,
            txOpen := upd st.txOpen t false }

/-- Whether the advancing commit must keep `P` indexed with an overlay: a ref stays at `P`, or
a pin other than the committer's (released already in `st₁`) holds `P` and no overlay serves
it. -/
def needOv (st₁ : S Snap Key Ov Sym Pin Ref) (P : Snap) : Prop :=
  isHead st₁ P ∨ (isPinned st₁ P ∧ ¬ ∃ o, st₁.ovSnap o = some P)

/-- The overlay `advance` builds only for a pin (not for a ref left behind). -/
def needPinOv (st₁ : S Snap Key Ov Sym Pin Ref) (P : Snap) : Prop :=
  ¬ isHead st₁ P ∧ isPinned st₁ P ∧ ¬ ∃ o, st₁.ovSnap o = some P

def advance (st₁ : S Snap Key Ov Sym Pin Ref) (k : Key) (fo : Ov) (P N : Snap) (x : Sym)
    (v : Nat) : S Snap Key Ov Sym Pin Ref :=
  let st₂ := if needOv st₁ P then register st₁ fo P k (fun _ => false) (st₁.matRows k)
             else st₁
  let st₃ := rebaseOverlays st₂ k x
  { st₃ with matSnap := upd st₃.matSnap k (some N),
             matRows := upd st₃.matRows k (upd (st₃.matRows k) x v) }

/-- A landing `advance` commit before its prune, counting a pin overlay built for a snapshot
that is no longer live (the step's own prune would discard it: a throwaway). -/
def commitAdvanced (st : S Snap Key Ov Sym Pin Ref) (t : Pin) (r : Ref) (P N : Snap) (x : Sym)
    (v : Nat) (k : Key) (fo : Ov) : S Snap Key Ov Sym Pin Ref :=
  let st₁ := land st t r P N x v
  let st₄ := advance st₁ k fo P N x v
  { st₄ with throwaway := wasted st₁ st₄ P st.throwaway }
where
  wasted (st₁ st₄ : S Snap Key Ov Sym Pin Ref) (P : Snap) (n : Nat) : Nat :=
    if needPinOv st₁ P ∧ ¬ live st₄ P then n + 1 else n

inductive Step : S Snap Key Ov Sym Pin Ref → S Snap Key Ov Sym Pin Ref → Prop where
  /-- `begin_tx`: pin the target ref's HEAD. -/
  | begin (st : S Snap Key Ov Sym Pin Ref) (t : Pin) (r : Ref) (s : Snap)
      (hClosed : st.txOpen t = false) (hNone : st.pins t = none) (hHead : st.refs r = some s) :
      Step st { st with txOpen := upd st.txOpen t true, pins := upd st.pins t (some s) }
  /-- `abort` -> `unpin`. -/
  | abort (st : S Snap Key Ov Sym Pin Ref) (t : Pin) (hOpen : st.txOpen t = true) :
      Step st (prune { st with txOpen := upd st.txOpen t false, pins := upd st.pins t none })
  /-- `rebase_tx` -> `narrow_pin` to the target's HEAD. -/
  | rebase (st : S Snap Key Ov Sym Pin Ref) (t : Pin) (r : Ref) (s : Snap)
      (hOpen : st.txOpen t = true) (hHead : st.refs r = some s) :
      Step st (prune { st with pins := upd st.pins t (some s) })
  /-- `insert_active_tx`: a durable lease pins a ref HEAD. -/
  | lease (st : S Snap Key Ov Sym Pin Ref) (l : Pin) (r : Ref) (s : Snap)
      (hNoTx : st.txOpen l = false) (hNone : st.pins l = none) (hHead : st.refs r = some s) :
      Step st { st with pins := upd st.pins l (some s) }
  /-- `delete_active_tx` / `reap_expired_txs`. -/
  | release (st : S Snap Key Ov Sym Pin Ref) (l : Pin) (hNoTx : st.txOpen l = false) :
      Step st (prune { st with pins := upd st.pins l none })
  /-- `create_branch`: shares an existing HEAD's index. -/
  | createRef (st : S Snap Key Ov Sym Pin Ref) (r r' : Ref) (s : Snap)
      (hFresh : st.refs r = none) (hHead : st.refs r' = some s) :
      Step st { st with refs := upd st.refs r (some s) }
  /-- `delete_ref`. -/
  | deleteRef (st : S Snap Key Ov Sym Pin Ref) (r : Ref) :
      Step st (prune { st with refs := upd st.refs r none })
  /-- `gc_sweep` step 0. -/
  | gcSweep (st : S Snap Key Ov Sym Pin Ref) : Step st (prune st)
  /-- A pin-only overlay outgrew the size budget: dropped, never materialized. -/
  | budgetDrop (st : S Snap Key Ov Sym Pin Ref) (o : Ov) (s : Snap)
      (hAt : st.ovSnap o = some s) (hNotHead : ¬ isHead st s) :
      Step st (prune { st with ovSnap := upd st.ovSnap o none, dropped := upd st.dropped s true })
  /-- A commit that loses its CAS: the whole transaction (pin release included) rolls back. -/
  | commitFails (st : S Snap Key Ov Sym Pin Ref) (t : Pin) (hOpen : st.txOpen t = true) :
      Step st st
  /-- Landing commit, `P` materialized under `k`, advancing `k` in place. -/
  | commitAdvance (st : S Snap Key Ov Sym Pin Ref) (t : Pin) (r : Ref) (P N : Snap) (x : Sym)
      (v : Nat) (k : Key) (fo : Ov)
      (hOpen : st.txOpen t = true) (hRef : st.refs r = some P) (hFresh : st.used N = false)
      (hMat : st.matSnap k = some P) (hFree : st.ovSnap fo = none) :
      Step st (prune (commitAdvanced st t r P N x v k fo))
  /-- Landing commit, `P` materialized under `k`: `N` diverges as an overlay over `k`. -/
  | commitDiverge (st : S Snap Key Ov Sym Pin Ref) (t : Pin) (r : Ref) (P N : Snap) (x : Sym)
      (v : Nat) (k : Key) (fo : Ov)
      (hOpen : st.txOpen t = true) (hRef : st.refs r = some P) (hFresh : st.used N = false)
      (hMat : st.matSnap k = some P) (hFree : st.ovSnap fo = none) :
      Step st (prune (register (land st t r P N x v) fo N k (fun y => decide (y = x))
                        (fun _ => v)))
  /-- Landing commit, `P` served by overlay `o` that nobody stays on: `o` moves to `N`. -/
  | commitMoveOv (st : S Snap Key Ov Sym Pin Ref) (t : Pin) (r : Ref) (P N : Snap) (x : Sym)
      (v : Nat) (o : Ov)
      (hOpen : st.txOpen t = true) (hRef : st.refs r = some P) (hFresh : st.used N = false)
      (hOv : st.ovSnap o = some P) (hAlone : ¬ live (land st t r P N x v) P) :
      Step st (prune (register (land st t r P N x v) o N (st.ovBase o)
                        (upd (st.ovMask o) x true) (upd (st.ovRows o) x v)))
  /-- Landing commit, `P` served by overlay `o`: `N` gets a copy of `o` plus the write. -/
  | commitCopyOv (st : S Snap Key Ov Sym Pin Ref) (t : Pin) (r : Ref) (P N : Snap) (x : Sym)
      (v : Nat) (o fo : Ov)
      (hOpen : st.txOpen t = true) (hRef : st.refs r = some P) (hFresh : st.used N = false)
      (hOv : st.ovSnap o = some P) (hFree : st.ovSnap fo = none) :
      Step st (prune (register (land st t r P N x v) fo N (st.ovBase o)
                        (upd (st.ovMask o) x true) (upd (st.ovRows o) x v)))

inductive Reachable (s₀ : Snap) (main : Ref) (k₀ : Key) (row : Sym → Nat) :
    S Snap Key Ov Sym Pin Ref → Prop where
  | init : Reachable s₀ main k₀ row (State.init s₀ main k₀ row)
  | step {a b} : Reachable s₀ main k₀ row a → Step a b → Reachable s₀ main k₀ row b


/-! ## Invariants -/

/-- Invariants that hold before AND after a prune. -/
structure Core (st : S Snap Key Ov Sym Pin Ref) : Prop where
  usedRef     : ∀ r s, st.refs r = some s → st.used s = true
  usedPin     : ∀ p s, st.pins p = some s → st.used s = true
  usedMat     : ∀ k s, st.matSnap k = some s → st.used s = true
  usedOv      : ∀ o s, st.ovSnap o = some s → st.used s = true
  usedDropped : ∀ s, st.dropped s = true → st.used s = true
  baseLive    : ∀ o s, st.ovSnap o = some s → basePresent st o
  matExact    : ∀ k s x, st.matSnap k = some s → st.matRows k x = st.truth s x
  ovExact     : ∀ o s x, st.ovSnap o = some s → ovRead st o x = st.truth s x
  keepsPin    : ∀ t, st.txOpen t = true → ∃ s, st.pins t = some s
  liveIndexed : ∀ s, live st s → indexed st s ∨ (st.dropped s = true ∧ ¬ isHead st s)
  noThrowaway : st.throwaway = 0

/-- Invariants a prune establishes: nothing outlives its HEADs, pins and overlays. -/
structure Pruned (st : S Snap Key Ov Sym Pin Ref) : Prop where
  ovLive  : ∀ o s, st.ovSnap o = some s → live st s
  matLive : ∀ k s, st.matSnap k = some s →
    live st s ∨ ∃ o s', st.ovSnap o = some s' ∧ st.ovBase o = k

def Inv (st : S Snap Key Ov Sym Pin Ref) : Prop := Core st ∧ Pruned st

/-! ## Prune -/

theorem prune_ov_some {st : S Snap Key Ov Sym Pin Ref} {o : Ov} {s : Snap}
    (h : (prune st).ovSnap o = some s) : st.ovSnap o = some s ∧ keepOv st o := by
  simp only [prune] at h
  by_cases hk : keepOv st o
  · simp only [hk, ↓reduceIte] at h; exact ⟨h, hk⟩
  · simp only [hk, ↓reduceIte] at h; cases h

theorem prune_mat_some {st : S Snap Key Ov Sym Pin Ref} {k : Key} {s : Snap}
    (h : (prune st).matSnap k = some s) : st.matSnap k = some s ∧ keepMat st k := by
  simp only [prune] at h
  by_cases hk : keepMat st k
  · simp only [hk, ↓reduceIte] at h; exact ⟨h, hk⟩
  · simp only [hk, ↓reduceIte] at h; cases h

theorem prune_keeps_ov {st : S Snap Key Ov Sym Pin Ref} {o : Ov} {s : Snap}
    (h : st.ovSnap o = some s) (hl : live st s) (hb : basePresent st o) :
    (prune st).ovSnap o = some s := by
  have hk : keepOv st o := ⟨s, h, hl, hb⟩
  simp only [prune, hk, ↓reduceIte]; exact h

theorem prune_keeps_mat {st : S Snap Key Ov Sym Pin Ref} {k : Key} {s : Snap}
    (h : st.matSnap k = some s) (hk : keepMat st k) : (prune st).matSnap k = some s := by
  simp only [prune, hk, ↓reduceIte]; exact h

/-- A prune keeps every invariant and establishes `Pruned`. -/
theorem core_prune {st : S Snap Key Ov Sym Pin Ref} (h : Core st) :
    Core (prune st) ∧ Pruned (prune st) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact h.usedRef
  · exact h.usedPin
  · intro k s hk; exact h.usedMat k s (prune_mat_some hk).1
  · intro o s ho; exact h.usedOv o s (prune_ov_some ho).1
  · exact h.usedDropped
  · intro o s ho
    obtain ⟨ho', hk⟩ := prune_ov_some ho
    obtain ⟨s', hb⟩ := h.baseLive o s ho'
    exact ⟨s', prune_keeps_mat hb (Or.inr ⟨o, hk, rfl⟩)⟩
  · intro k s x hk; exact h.matExact k s x (prune_mat_some hk).1
  · intro o s x ho; exact h.ovExact o s x (prune_ov_some ho).1
  · exact h.keepsPin
  · intro s hl
    rcases h.liveIndexed s hl with (⟨k, hk⟩ | ⟨o, ho⟩) | hd
    · exact Or.inl (Or.inl ⟨k, prune_keeps_mat hk (Or.inl ⟨s, hk, hl⟩)⟩)
    · exact Or.inl (Or.inr ⟨o, prune_keeps_ov ho hl (h.baseLive o s ho)⟩)
    · exact Or.inr hd
  · exact h.noThrowaway
  · intro o s ho
    obtain ⟨ho', s', ho'', hl, _⟩ := prune_ov_some ho
    rw [ho'] at ho''; cases ho''; exact hl
  · intro k s hk
    obtain ⟨hk', hkeep⟩ := prune_mat_some hk
    rcases hkeep with ⟨s', hs', hl⟩ | ⟨o, ho, hbase⟩
    · rw [hk'] at hs'; cases hs'; exact Or.inl hl
    · obtain ⟨s', hs', hl, hb⟩ := ho
      exact Or.inr ⟨o, s', prune_keeps_ov hs' hl hb, hbase⟩

theorem inv_of_prune {st : S Snap Key Ov Sym Pin Ref} (h : Core st) : Inv (prune st) :=
  core_prune h

/-! ## Initial state -/

theorem inv_init (s₀ : Snap) (main : Ref) (k₀ : Key) (row : Sym → Nat) :
    Inv (State.init s₀ main k₀ row : S Snap Key Ov Sym Pin Ref) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro r s h
    simp only [State.init] at h ⊢
    by_cases hr : r = main
    · simp only [hr, ↓reduceIte, Option.some.injEq] at h; subst h; simp
    · simp only [hr, ↓reduceIte] at h; cases h
  · intro p s h; cases h
  · intro k s h
    simp only [State.init] at h ⊢
    by_cases hk : k = k₀
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h; subst h; simp
    · simp only [hk, ↓reduceIte] at h; cases h
  · intro o s h; cases h
  · intro s h; cases h
  · intro o s h; cases h
  · intro k s x _; rfl
  · intro o s x h; cases h
  · intro t h; cases h
  · intro s hl
    rcases hl with ⟨r, hr⟩ | ⟨p, hp⟩
    · simp only [State.init] at hr
      by_cases hm : r = main
      · simp only [hm, ↓reduceIte, Option.some.injEq] at hr; subst hr
        exact Or.inl (Or.inl ⟨k₀, by simp [State.init]⟩)
      · simp only [hm, ↓reduceIte] at hr; cases hr
    · cases hp
  · rfl
  · intro o s h; cases h
  · intro k s h
    simp only [State.init] at h
    by_cases hk : k = k₀
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h; subst h
      exact Or.inl (Or.inl ⟨main, by simp [State.init]⟩)
    · simp only [hk, ↓reduceIte] at h; cases h

/-! ## Steps that only change pins / refs -/

/-- Fewer (or equal) live snapshots and HEADs, same index: `Core` carries over. -/
theorem core_shrink {st st' : S Snap Key Ov Sym Pin Ref} (h : Core st)
    (hTruth : st'.truth = st.truth) (hUsed : st'.used = st.used)
    (hMat : st'.matSnap = st.matSnap) (hMR : st'.matRows = st.matRows)
    (hOv : st'.ovSnap = st.ovSnap) (hOB : st'.ovBase = st.ovBase)
    (hOM : st'.ovMask = st.ovMask) (hOR : st'.ovRows = st.ovRows)
    (hDr : st'.dropped = st.dropped) (hTh : st'.throwaway = st.throwaway)
    (hRefs : ∀ r s, st'.refs r = some s → st.refs r = some s)
    (hPins : ∀ p s, st'.pins p = some s → live st s)
    (hKeep : ∀ t, st'.txOpen t = true → ∃ s, st'.pins t = some s) : Core st' := by
  have hHead : ∀ s, isHead st' s → isHead st s := fun s ⟨r, hr⟩ => ⟨r, hRefs r s hr⟩
  have hLive : ∀ s, live st' s → live st s := by
    intro s hs
    rcases hs with hh | ⟨p, hp⟩
    · exact Or.inl (hHead s hh)
    · exact hPins p s hp
  have hUsedLive : ∀ s, live st s → st.used s = true := by
    intro s hs
    rcases hs with ⟨r, hr⟩ | ⟨p, hp⟩
    · exact h.usedRef r s hr
    · exact h.usedPin p s hp
  have hRead : ∀ o x, ovRead st' o x = ovRead st o x := by
    intro o x; simp only [ovRead, hOM, hOR, hOB, hMR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hKeep, ?_, ?_⟩
  · intro r s hr; rw [hUsed]; exact h.usedRef r s (hRefs r s hr)
  · intro p s hp; rw [hUsed]; exact hUsedLive s (hPins p s hp)
  · intro k s hk; rw [hUsed]; rw [hMat] at hk; exact h.usedMat k s hk
  · intro o s ho; rw [hUsed]; rw [hOv] at ho; exact h.usedOv o s ho
  · intro s hs; rw [hUsed]; rw [hDr] at hs; exact h.usedDropped s hs
  · intro o s ho
    rw [hOv] at ho
    obtain ⟨s', hs'⟩ := h.baseLive o s ho
    exact ⟨s', by rw [hMat, hOB]; exact hs'⟩
  · intro k s x hk; rw [hMR, hTruth]; rw [hMat] at hk; exact h.matExact k s x hk
  · intro o s x ho; rw [hRead, hTruth]; rw [hOv] at ho; exact h.ovExact o s x ho
  · intro s hs
    rcases h.liveIndexed s (hLive s hs) with (⟨k, hk⟩ | ⟨o, ho⟩) | ⟨hd, hnh⟩
    · exact Or.inl (Or.inl ⟨k, by rw [hMat]; exact hk⟩)
    · exact Or.inl (Or.inr ⟨o, by rw [hOv]; exact ho⟩)
    · exact Or.inr ⟨by rw [hDr]; exact hd, fun hh => hnh (hHead s hh)⟩
  · rw [hTh]; exact h.noThrowaway

/-- More (or equal) live snapshots, every new one a ref HEAD of `st`: `Inv` carries over. -/
theorem inv_grow {st st' : S Snap Key Ov Sym Pin Ref} (h : Inv st)
    (hTruth : st'.truth = st.truth) (hUsed : st'.used = st.used)
    (hMat : st'.matSnap = st.matSnap) (hMR : st'.matRows = st.matRows)
    (hOv : st'.ovSnap = st.ovSnap) (hOB : st'.ovBase = st.ovBase)
    (hOM : st'.ovMask = st.ovMask) (hOR : st'.ovRows = st.ovRows)
    (hDr : st'.dropped = st.dropped) (hTh : st'.throwaway = st.throwaway)
    (hNew : ∀ s, live st' s → live st s ∨ isHead st s)
    (hOld : ∀ s, live st s → live st' s)
    (hHeadNew : ∀ s, isHead st' s → isHead st s)
    (hKeep : ∀ t, st'.txOpen t = true → ∃ s, st'.pins t = some s)
    (hRefsUsed : ∀ r s, st'.refs r = some s → st.used s = true)
    (hPinsUsed : ∀ p s, st'.pins p = some s → st.used s = true) : Inv st' := by
  obtain ⟨hc, hp⟩ := h
  have hRead : ∀ o x, ovRead st' o x = ovRead st o x := by
    intro o x; simp only [ovRead, hOM, hOR, hOB, hMR]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hKeep, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro r s hr; rw [hUsed]; exact hRefsUsed r s hr
  · intro p s hq; rw [hUsed]; exact hPinsUsed p s hq
  · intro k s hk; rw [hUsed]; rw [hMat] at hk; exact hc.usedMat k s hk
  · intro o s ho; rw [hUsed]; rw [hOv] at ho; exact hc.usedOv o s ho
  · intro s hs; rw [hUsed]; rw [hDr] at hs; exact hc.usedDropped s hs
  · intro o s ho
    rw [hOv] at ho
    obtain ⟨s', hs'⟩ := hc.baseLive o s ho
    exact ⟨s', by rw [hMat, hOB]; exact hs'⟩
  · intro k s x hk; rw [hMR, hTruth]; rw [hMat] at hk; exact hc.matExact k s x hk
  · intro o s x ho; rw [hRead, hTruth]; rw [hOv] at ho; exact hc.ovExact o s x ho
  · intro s hs
    have hl : live st s := (hNew s hs).elim id Or.inl
    rcases hc.liveIndexed s hl with (⟨k, hk⟩ | ⟨o, ho⟩) | ⟨hd, hnh⟩
    · exact Or.inl (Or.inl ⟨k, by rw [hMat]; exact hk⟩)
    · exact Or.inl (Or.inr ⟨o, by rw [hOv]; exact ho⟩)
    · exact Or.inr ⟨by rw [hDr]; exact hd, fun hh => hnh (hHeadNew s hh)⟩
  · rw [hTh]; exact hc.noThrowaway
  · intro o s ho; rw [hOv] at ho; exact hOld s (hp.ovLive o s ho)
  · intro k s hk
    rw [hMat] at hk
    rcases hp.matLive k s hk with hl | ⟨o, s', ho, hb⟩
    · exact Or.inl (hOld s hl)
    · exact Or.inr ⟨o, s', by rw [hOv]; exact ho, by rw [hOB]; exact hb⟩

/-! ## Landing commits -/

section Landing

variable {st : S Snap Key Ov Sym Pin Ref} {t : Pin} {r : Ref} {P N : Snap} {x : Sym} {v : Nat}

theorem used_of_live (h : Core st) {s : Snap} (hs : live st s) : st.used s = true := by
  rcases hs with ⟨r, hr⟩ | ⟨p, hp⟩
  · exact h.usedRef r s hr
  · exact h.usedPin p s hp

theorem ne_of_used {s : Snap} (hFresh : st.used N = false) (hs : st.used s = true) : s ≠ N := by
  intro he; subst he; rw [hFresh] at hs; cases hs

theorem land_live (_h : Core st) (_hFresh : st.used N = false) {s : Snap}
    (hs : live (land st t r P N x v) s) : s = N ∨ live st s := by
  rcases hs with ⟨r', hr'⟩ | ⟨p, hp⟩
  · by_cases hr : r' = r
    · subst hr; simp [land] at hr'; exact Or.inl hr'.symm
    · simp only [land] at hr'; rw [upd_ne _ _ hr] at hr'; exact Or.inr (Or.inl ⟨r', hr'⟩)
  · by_cases ht : p = t
    · subst ht; simp [land] at hp
    · simp only [land] at hp; rw [upd_ne _ _ ht] at hp; exact Or.inr (Or.inr ⟨p, hp⟩)

theorem land_head (_hFresh : st.used N = false) (_h : Core st) {s : Snap}
    (hs : isHead (land st t r P N x v) s) (hsN : s ≠ N) : isHead st s := by
  obtain ⟨r', hr'⟩ := hs
  by_cases hr : r' = r
  · subst hr; simp [land] at hr'; exact absurd hr'.symm hsN
  · simp only [land] at hr'; rw [upd_ne _ _ hr] at hr'; exact ⟨r', hr'⟩

theorem land_truth_old (hFresh : st.used N = false) {s : Snap} (hs : st.used s = true) :
    (land st t r P N x v).truth s = st.truth s := by
  simp only [land]; rw [upd_ne _ _ (ne_of_used hFresh hs)]

theorem land_truth_new : (land st t r P N x v).truth N = upd (st.truth P) x v := by
  simp [land]

/-- Facts every landing commit's maintenance relies on. -/
theorem land_core_parts (h : Core st) (hOpen : st.txOpen t = true) (hRef : st.refs r = some P)
    (hFresh : st.used N = false) :
    (∀ r' s, (land st t r P N x v).refs r' = some s → (land st t r P N x v).used s = true) ∧
    (∀ p s, (land st t r P N x v).pins p = some s → (land st t r P N x v).used s = true) ∧
    (∀ t', (land st t r P N x v).txOpen t' = true →
      ∃ s, (land st t r P N x v).pins t' = some s) ∧
    P ≠ N := by
  refine ⟨?_, ?_, ?_, ne_of_used hFresh (h.usedRef r P hRef)⟩
  · intro r' s hr'
    by_cases hr : r' = r
    · subst hr; simp [land] at hr'; subst hr'; simp [land]
    · simp only [land] at hr' ⊢; rw [upd_ne _ _ hr] at hr'
      have hu := h.usedRef r' s hr'
      rw [upd_ne _ _ (ne_of_used hFresh hu)]; exact hu
  · intro p s hp
    by_cases ht : p = t
    · subst ht; simp [land] at hp
    · simp only [land] at hp ⊢; rw [upd_ne _ _ ht] at hp
      have hu := h.usedPin p s hp
      rw [upd_ne _ _ (ne_of_used hFresh hu)]; exact hu
  · intro t' ho
    by_cases ht : t' = t
    · subst ht; simp [land] at ho
    · simp only [land] at ho ⊢; rw [upd_ne _ _ ht] at ho; rw [upd_ne _ _ ht]
      exact h.keepsPin t' ho

/-- `N` gets a fresh overlay `fo` over `base` reading exactly `upd (truth P) x v`. -/
theorem core_register_new (h : Core st) (hOpen : st.txOpen t = true)
    (hRef : st.refs r = some P) (hFresh : st.used N = false) {fo : Ov} {base : Key}
    {mask : Sym → Bool} {rows : Sym → Nat}
    (hFree : ∀ o' s, st.ovSnap o' = some s → o' ≠ fo ∨ s = P)
    (hBase : ∃ s, st.matSnap base = some s)
    (hRead : ∀ y, (if mask y = true then rows y else st.matRows base y) = upd (st.truth P) x v y)
    (hStay : ∀ s, live (land st t r P N x v) s → s ≠ N →
      ∀ o', st.ovSnap o' = some s → o' = fo → False) :
    Core (register (land st t r P N x v) fo N base mask rows) := by
  obtain ⟨hUR, hUP, hKP, hPN⟩ := land_core_parts (x := x) (v := v) h hOpen hRef hFresh
  have hOvOld : ∀ o' s, o' ≠ fo → (register (land st t r P N x v) fo N base mask rows).ovSnap o'
      = some s → st.ovSnap o' = some s := by
    intro o' s hne ho; simp only [register, land] at ho; rw [upd_ne _ _ hne] at ho; exact ho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hUR
  · exact hUP
  · intro k s hk
    simp only [register, land] at hk ⊢
    have hu := h.usedMat k s hk
    rw [upd_ne _ _ (ne_of_used hFresh hu)]; exact hu
  · intro o' s ho
    by_cases he : o' = fo
    · subst he; simp [register, land] at ho; subst ho; simp [register, land]
    · have ho' := hOvOld o' s he ho
      have hu := h.usedOv o' s ho'
      simp only [register, land]; rw [upd_ne _ _ (ne_of_used hFresh hu)]; exact hu
  · intro s hs
    simp only [register, land] at hs ⊢
    have hu := h.usedDropped s hs
    rw [upd_ne _ _ (ne_of_used hFresh hu)]; exact hu
  · intro o' s ho
    by_cases he : o' = fo
    · subst he; obtain ⟨s', hs'⟩ := hBase
      exact ⟨s', by simp [register, land]; exact hs'⟩
    · obtain ⟨s', hs'⟩ := h.baseLive o' s (hOvOld o' s he ho)
      exact ⟨s', by simp only [register, land]; rw [upd_ne _ _ he]; exact hs'⟩
  · intro k s y hk
    simp only [register, land] at hk ⊢
    have hu := h.usedMat k s hk
    rw [upd_ne _ _ (ne_of_used hFresh hu)]; exact h.matExact k s y hk
  · intro o' s y ho
    by_cases he : o' = fo
    · subst he; simp [register, land] at ho; subst ho
      simp only [ovRead, register, land, upd_same]; exact hRead y
    · have ho' := hOvOld o' s he ho
      have hu := h.usedOv o' s ho'
      have hr := h.ovExact o' s y ho'
      have hsN := ne_of_used hFresh hu
      simp only [ovRead] at hr
      simp only [ovRead, register, land, upd, he, hsN, ↓reduceIte]
      exact hr
  · exact hKP
  · intro s hs
    have hl := hs
    simp only [live, isHead, isPinned, register] at hl
    have hl' : live (land st t r P N x v) s := hl
    rcases land_live h hFresh hl' with hsN | hso
    · subst hsN; exact Or.inl (Or.inr ⟨fo, by simp [register]⟩)
    · by_cases hsN : s = N
      · subst hsN; exact Or.inl (Or.inr ⟨fo, by simp [register]⟩)
      · rcases h.liveIndexed s hso with (⟨k, hk⟩ | ⟨o', ho'⟩) | ⟨hd, hnh⟩
        · exact Or.inl (Or.inl ⟨k, by simp only [register, land]; exact hk⟩)
        · have hne : o' ≠ fo := fun he => hStay s hl' hsN o' ho' he
          exact Or.inl (Or.inr ⟨o', by simp only [register, land]; rw [upd_ne _ _ hne]; exact ho'⟩)
        · refine Or.inr ⟨by simp only [register, land]; exact hd, fun hh => hnh ?_⟩
          exact land_head (t := t) (P := P) (x := x) (v := v) hFresh h
            (show isHead (land st t r P N x v) s from hh) hsN
  · simp only [register, land]; exact h.noThrowaway

end Landing

/-! ## The advancing commit -/

section Advance

variable {st : S Snap Key Ov Sym Pin Ref}

/-- Pre-image adoption + advancing the base never changes what any overlay reads. -/
theorem advance_read (st₂ : S Snap Key Ov Sym Pin Ref) (k : Key) (N : Snap) (x : Sym) (v : Nat)
    (o : Ov) (y : Sym) :
    ovRead ({ rebaseOverlays st₂ k x with
      matSnap := upd (rebaseOverlays st₂ k x).matSnap k (some N),
      matRows := upd (rebaseOverlays st₂ k x).matRows k
        (upd ((rebaseOverlays st₂ k x).matRows k) x v) }) o y = ovRead st₂ o y := by
  simp only [ovRead, rebaseOverlays]
  by_cases hb : st₂.ovBase o = k
  · by_cases hy : y = x
    · subst hy
      by_cases hm : st₂.ovMask o y = true
      · simp [hb, hm]
      · simp [hb, hm]
    · simp [hb, hy, upd]
  · simp [hb, upd]

theorem core_advance (h : Core st) {t : Pin} {r : Ref} {P N : Snap} {x : Sym} {v : Nat}
    {k : Key} {fo : Ov}
    (hOpen : st.txOpen t = true) (hRef : st.refs r = some P) (hFresh : st.used N = false)
    (hMat : st.matSnap k = some P) (hFree : st.ovSnap fo = none) :
    Core (commitAdvanced st t r P N x v k fo) := by
  obtain ⟨hUR, hUP, hKP, hPN⟩ := land_core_parts (x := x) (v := v) h hOpen hRef hFresh
  -- `st₂`: the optional overlay for `P`.
  let st₁ := land st t r P N x v
  let st₂ := if needOv st₁ P then register st₁ fo P k (fun _ => false) (st₁.matRows k) else st₁
  have h₂ : st₂.truth = st₁.truth ∧ st₂.used = st₁.used ∧ st₂.refs = st₁.refs ∧
      st₂.pins = st₁.pins ∧ st₂.txOpen = st₁.txOpen ∧ st₂.matSnap = st₁.matSnap ∧
      st₂.matRows = st₁.matRows ∧ st₂.dropped = st₁.dropped := by
    by_cases hn : needOv st₁ P <;> simp [st₂, hn, register]
  obtain ⟨h₂T, h₂U, h₂R, h₂P, h₂O, h₂M, h₂MR, h₂D⟩ := h₂
  have e₂ : needOv st₁ P → st₂ = register st₁ fo P k (fun _ => false) (st₁.matRows k) :=
    fun hn => by simp only [st₂, hn, ↓reduceIte]
  have e₂' : ¬ needOv st₁ P → st₂ = st₁ := fun hn => by simp only [st₂, hn, ↓reduceIte]
  have hFresh₁ : st₁.used N = true := by simp [st₁, land]
  -- Overlays of `st₂`: the old ones, plus `fo` at `P` when registered.
  have hOv₂ : ∀ o s, st₂.ovSnap o = some s →
      (o ≠ fo ∧ st.ovSnap o = some s) ∨ (o = fo ∧ s = P ∧ needOv st₁ P) := by
    intro o s ho
    by_cases hn : needOv st₁ P
    · simp only [st₂, hn, ↓reduceIte, register] at ho
      by_cases he : o = fo
      · subst he; simp at ho; exact Or.inr ⟨rfl, ho.symm, hn⟩
      · rw [upd_ne _ _ he] at ho; exact Or.inl ⟨he, ho⟩
    · simp only [st₂, hn, ↓reduceIte] at ho
      refine Or.inl ⟨fun he => ?_, ho⟩
      subst he
      have ho' : st.ovSnap o = some s := ho
      rw [hFree] at ho'; cases ho'
  have hOldOv₂ : ∀ o s, st.ovSnap o = some s → st₂.ovSnap o = some s := by
    intro o s ho
    have hne : o ≠ fo := fun he => by subst he; rw [hFree] at ho; cases ho
    by_cases hn : needOv st₁ P
    · simp only [st₂, hn, ↓reduceIte, register]; rw [upd_ne _ _ hne]; exact ho
    · simp only [st₂, hn, ↓reduceIte]; exact ho
  have hRead₂ : ∀ o s y, st₂.ovSnap o = some s → ovRead st₂ o y = st₁.truth s y := by
    intro o s y ho
    rcases hOv₂ o s ho with ⟨hne, ho'⟩ | ⟨he, hs, hn⟩
    · have hu := h.usedOv o s ho'
      have hr := h.ovExact o s y ho'
      have hb : st₂.ovBase o = st.ovBase o ∧ st₂.ovMask o = st.ovMask o ∧
          st₂.ovRows o = st.ovRows o := by
        by_cases hn : needOv st₁ P
        · rw [e₂ hn]; simp only [register, upd, hne, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩
        · rw [e₂' hn]; exact ⟨rfl, rfl, rfl⟩
      simp only [ovRead, hb.1, hb.2.1, hb.2.2, h₂MR] at hr ⊢
      simp only [st₁, land] at hr ⊢
      rw [upd_ne _ _ (ne_of_used hFresh hu)]; exact hr
    · subst he; subst hs
      simp only [ovRead, st₂, hn, ↓reduceIte, register, upd_same]
      simp only [st₁, land, Bool.false_eq_true, ↓reduceIte]
      rw [upd_ne _ _ hPN]; exact h.matExact k _ y hMat
  have hBase₂ : ∀ o s, st₂.ovSnap o = some s → ∃ s', st₂.matSnap (st₂.ovBase o) = some s' := by
    intro o s ho
    rcases hOv₂ o s ho with ⟨hne, ho'⟩ | ⟨he, _, hn⟩
    · obtain ⟨s', hs'⟩ := h.baseLive o s ho'
      refine ⟨s', ?_⟩
      have hb : st₂.ovBase o = st.ovBase o := by
        by_cases hn : needOv st₁ P
        · rw [e₂ hn]; simp only [register, upd, hne, ↓reduceIte]; rfl
        · rw [e₂' hn]; rfl
      rw [hb, h₂M]; exact hs'
    · subst he
      refine ⟨P, ?_⟩
      simp only [st₂, hn, ↓reduceIte, register, upd_same]; exact hMat
  -- The advanced state.
  have hEq : commitAdvanced st t r P N x v k fo =
      { rebaseOverlays st₂ k x with
        matSnap := upd (rebaseOverlays st₂ k x).matSnap k (some N),
        matRows := upd (rebaseOverlays st₂ k x).matRows k
          (upd ((rebaseOverlays st₂ k x).matRows k) x v),
        throwaway := commitAdvanced.wasted st₁ (advance st₁ k fo P N x v) P st.throwaway } := by
    rfl
  rw [hEq]
  have hLive₄ : ∀ s, live (advance st₁ k fo P N x v) s ↔ live st₁ s := by
    intro s
    by_cases hn : needOv st₁ P <;>
      simp [advance, rebaseOverlays, register, hn, live, isHead, isPinned]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r' s hr'; simp only [rebaseOverlays, h₂R, h₂U] at hr' ⊢; exact hUR r' s hr'
  · intro p s hp; simp only [rebaseOverlays, h₂P, h₂U] at hp ⊢; exact hUP p s hp
  · intro k' s hk'
    simp only [rebaseOverlays, h₂M, h₂U] at hk' ⊢
    by_cases he : k' = k
    · subst he; simp at hk'; subst hk'; exact hFresh₁
    · rw [upd_ne _ _ he] at hk'
      have hu := h.usedMat k' s hk'
      simp only [st₁, land]; rw [upd_ne _ _ (ne_of_used hFresh hu)]; exact hu
  · intro o s ho
    simp only [rebaseOverlays, h₂U] at ho ⊢
    rcases hOv₂ o s ho with ⟨_, ho'⟩ | ⟨_, hs, _⟩
    · have hu := h.usedOv o s ho'
      simp only [st₁, land]; rw [upd_ne _ _ (ne_of_used hFresh hu)]; exact hu
    · rw [hs]; have hu := h.usedRef r P hRef
      simp only [st₁, land]; rw [upd_ne _ _ hPN]; exact hu
  · intro s hs
    simp only [rebaseOverlays, h₂D, h₂U] at hs ⊢
    have hu := h.usedDropped s hs
    simp only [st₁, land]; rw [upd_ne _ _ (ne_of_used hFresh hu)]; exact hu
  · intro o s ho
    simp only [basePresent, rebaseOverlays] at ho ⊢
    obtain ⟨s', hs'⟩ := hBase₂ o s ho
    by_cases he : st₂.ovBase o = k
    · exact ⟨N, by rw [he]; simp⟩
    · exact ⟨s', by rw [upd_ne _ _ he]; exact hs'⟩
  · intro k' s y hk'
    simp only [rebaseOverlays, h₂M, h₂MR, h₂T] at hk' ⊢
    by_cases he : k' = k
    · subst he; simp at hk'; subst hk'
      simp only [upd_same, st₁, land]
      by_cases hy : y = x
      · subst hy; simp
      · rw [upd_ne _ _ hy, upd_ne _ _ hy]; exact h.matExact k' P y hMat
    · rw [upd_ne _ _ he] at hk' ⊢
      have hu := h.usedMat k' s hk'
      simp only [st₁, land]; rw [upd_ne _ _ (ne_of_used hFresh hu)]
      exact h.matExact k' s y hk'
  · intro o s y ho
    have ho₂ : st₂.ovSnap o = some s := by simpa [rebaseOverlays] using ho
    have hr := advance_read st₂ k N x v o y
    have hr' := hRead₂ o s y ho₂
    simp only [ovRead] at hr hr' ⊢
    rw [hr, hr']
    simp [rebaseOverlays, h₂T]
  · intro t' ho
    simp only [rebaseOverlays, h₂O, h₂P] at ho ⊢; exact hKP t' ho
  · intro s hs
    have hs₁ : live st₁ s := by
      have := (hLive₄ s).1
      apply this
      simpa [advance, live, isHead, isPinned, rebaseOverlays] using hs
    by_cases hsN : s = N
    · subst hsN; exact Or.inl (Or.inl ⟨k, by simp [rebaseOverlays]⟩)
    · by_cases hsP : s = P
      · subst hsP
        by_cases hn : needOv st₁ s
        · refine Or.inl (Or.inr ⟨fo, ?_⟩)
          simp [rebaseOverlays, st₂, hn, register]
        · -- No overlay registered: `P` is only pinned, and an overlay already serves it.
          have hpin : isPinned st₁ s ∧ ∃ o, st₁.ovSnap o = some s := by
            simp only [needOv, not_or, not_and, Classical.not_not] at hn
            rcases hs₁ with hh | hp
            · exact absurd hh hn.1
            · exact ⟨hp, hn.2 hp⟩
          obtain ⟨o, ho⟩ := hpin.2
          refine Or.inl (Or.inr ⟨o, ?_⟩)
          have : st₂.ovSnap o = some s := by simp [st₂, hn]; exact ho
          simpa [rebaseOverlays] using this
      · rcases land_live h hFresh hs₁ with hN | hso
        · exact absurd hN hsN
        · rcases h.liveIndexed s hso with (⟨k', hk'⟩ | ⟨o, ho⟩) | ⟨hd, hnh⟩
          · have hne : k' ≠ k := fun he => by subst he; rw [hMat] at hk'; cases hk'; exact hsP rfl
            exact Or.inl (Or.inl ⟨k', by
              simp only [rebaseOverlays, h₂M]; rw [upd_ne _ _ hne]; exact hk'⟩)
          · exact Or.inl (Or.inr ⟨o, by simp only [rebaseOverlays]; exact hOldOv₂ o s ho⟩)
          · refine Or.inr ⟨by simp only [rebaseOverlays, h₂D, st₁, land]; exact hd, ?_⟩
            intro hh
            apply hnh
            have hh₁ : isHead st₁ s := by
              simpa [isHead, rebaseOverlays, h₂R] using hh
            exact land_head hFresh h hh₁ hsN
  · -- No throwaway: a pin overlay is only built for a snapshot a foreign pin still holds.
    simp only [commitAdvanced.wasted]
    split
    · rename_i hw
      exact absurd ((hLive₄ P).2 (Or.inr hw.1.2.1)) hw.2
    · exact h.noThrowaway

end Advance

/-! ## Every step preserves `Inv` -/

/-- A new pin `p` on ref HEAD `s` (`begin_tx`, a durable lease): nothing is pruned, and every
invariant carries over. -/
theorem inv_pin {st : S Snap Key Ov Sym Pin Ref} (hc : Core st) (hp : Pruned st) {txOpen' : Pin → Bool}
    (p : Pin) (r : Ref) (s : Snap) (hNone : st.pins p = none) (hHead : st.refs r = some s)
    (hKeep : ∀ t, txOpen' t = true → ∃ s', upd st.pins p (some s) t = some s') :
    Inv { st with pins := upd st.pins p (some s), txOpen := txOpen' } := by
  refine inv_grow ⟨hc, hp⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ hKeep ?_ ?_
  · intro s' hs'
    rcases hs' with hh | ⟨q, hq⟩
    · exact Or.inl (Or.inl hh)
    · by_cases hqp : q = p
      · subst hqp; simp at hq; subst hq; exact Or.inr ⟨r, hHead⟩
      · simp only [] at hq; rw [upd_ne _ _ hqp] at hq; exact Or.inl (Or.inr ⟨q, hq⟩)
  · intro s' hs'
    rcases hs' with hh | ⟨q, hq⟩
    · exact Or.inl hh
    · have hqp : q ≠ p := fun he => by subst he; rw [hNone] at hq; cases hq
      exact Or.inr ⟨q, by simp only []; rw [upd_ne _ _ hqp]; exact hq⟩
  · intro s' hh; exact hh
  · intro r' s' hr'; exact hc.usedRef r' s' hr'
  · intro q s' hq
    by_cases hqp : q = p
    · subst hqp; simp at hq; subst hq; exact hc.usedRef r _ hHead
    · simp only [] at hq; rw [upd_ne _ _ hqp] at hq; exact hc.usedPin q s' hq

theorem step_inv {st st' : S Snap Key Ov Sym Pin Ref} (h : Inv st) (hs : Step st st') :
    Inv st' := by
  obtain ⟨hc, hp⟩ := h
  cases hs with
  | begin t r s hClosed hNone hHead =>
    exact inv_pin hc hp t r s hNone hHead (fun t' ho => by
      by_cases ht : t' = t
      · subst ht; exact ⟨s, by simp⟩
      · rw [upd_ne _ _ ht] at ho; rw [upd_ne _ _ ht]; exact hc.keepsPin t' ho)
  | abort t hOpen =>
    refine inv_of_prune (core_shrink hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ _ h => h) ?_ ?_)
    · intro p s hq
      by_cases ht : p = t
      · subst ht; simp at hq
      · simp only [] at hq; rw [upd_ne _ _ ht] at hq; exact Or.inr ⟨p, hq⟩
    · intro t' ho
      by_cases ht : t' = t
      · subst ht; simp at ho
      · simp only [] at ho ⊢; rw [upd_ne _ _ ht] at ho ⊢; exact hc.keepsPin t' ho
  | rebase t r s hOpen hHead =>
    refine inv_of_prune (core_shrink hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ _ h => h) ?_ ?_)
    · intro p s' hq
      by_cases ht : p = t
      · subst ht; simp at hq; subst hq; exact Or.inl ⟨r, hHead⟩
      · simp only [] at hq; rw [upd_ne _ _ ht] at hq; exact Or.inr ⟨p, hq⟩
    · intro t' ho
      by_cases ht : t' = t
      · subst ht; exact ⟨s, by simp⟩
      · simp only [] at ho ⊢; rw [upd_ne _ _ ht]; exact hc.keepsPin t' ho
  | lease l r s hNoTx hNone hHead =>
    exact inv_pin hc hp l r s hNone hHead (fun t' ho => by
      by_cases ht : t' = l
      · subst ht; rw [hNoTx] at ho; cases ho
      · rw [upd_ne _ _ ht]; exact hc.keepsPin t' ho)
  | release l hNoTx =>
    refine inv_of_prune (core_shrink hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ _ h => h) ?_ ?_)
    · intro p s hq
      by_cases ht : p = l
      · subst ht; simp at hq
      · simp only [] at hq; rw [upd_ne _ _ ht] at hq; exact Or.inr ⟨p, hq⟩
    · intro t' ho
      by_cases ht : t' = l
      · subst ht; rw [hNoTx] at ho; cases ho
      · simp only []; rw [upd_ne _ _ ht]; exact hc.keepsPin t' ho
  | createRef r r' s hFresh hHead =>
    refine inv_grow ⟨hc, hp⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ hc.keepsPin ?_
      hc.usedPin
    · intro s' hs'
      rcases hs' with ⟨r'', hr''⟩ | hq
      · by_cases hr : r'' = r
        · subst hr; simp at hr''; subst hr''; exact Or.inr ⟨r', hHead⟩
        · dsimp only at hr''; rw [upd_ne _ _ hr] at hr''; exact Or.inl (Or.inl ⟨r'', hr''⟩)
      · exact Or.inl (Or.inr hq)
    · intro s' hs'
      rcases hs' with ⟨r'', hr''⟩ | hq
      · by_cases hr : r'' = r
        · subst hr; rw [hFresh] at hr''; cases hr''
        · exact Or.inl ⟨r'', by simp only []; rw [upd_ne _ _ hr]; exact hr''⟩
      · exact Or.inr hq
    · intro s' hh
      obtain ⟨r'', hr''⟩ := hh
      by_cases hr : r'' = r
      · subst hr; simp at hr''; subst hr''; exact ⟨r', hHead⟩
      · dsimp only at hr''; rw [upd_ne _ _ hr] at hr''; exact ⟨r'', hr''⟩
    · intro r'' s' hr''
      by_cases hr : r'' = r
      · subst hr; simp at hr''; subst hr''; exact hc.usedRef r' _ hHead
      · simp only [] at hr''; rw [upd_ne _ _ hr] at hr''; exact hc.usedRef r'' s' hr''
  | deleteRef r =>
    refine inv_of_prune (core_shrink hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ hc.keepsPin)
    · intro r' s hr'
      by_cases hr : r' = r
      · subst hr; simp at hr'
      · simp only [] at hr'; rw [upd_ne _ _ hr] at hr'; exact hr'
    · intro p s hq; exact Or.inr ⟨p, hq⟩
  | gcSweep => exact inv_of_prune hc
  | budgetDrop o s hAt hNotHead =>
    refine inv_of_prune ⟨hc.usedRef, hc.usedPin, hc.usedMat, ?_, ?_, ?_, hc.matExact, ?_,
      hc.keepsPin, ?_, hc.noThrowaway⟩
    · intro o' s' ho'
      by_cases he : o' = o
      · subst he; simp at ho'
      · simp only [] at ho'; rw [upd_ne _ _ he] at ho'; exact hc.usedOv o' s' ho'
    · intro s' hs'
      by_cases he : s' = s
      · subst he; exact hc.usedOv o s' hAt
      · simp only [] at hs'; rw [upd_ne _ _ he] at hs'; exact hc.usedDropped s' hs'
    · intro o' s' ho'
      by_cases he : o' = o
      · subst he; simp at ho'
      · simp only [] at ho'; rw [upd_ne _ _ he] at ho'; exact hc.baseLive o' s' ho'
    · intro o' s' x ho'
      by_cases he : o' = o
      · subst he; simp at ho'
      · simp only [] at ho'; rw [upd_ne _ _ he] at ho'; exact hc.ovExact o' s' x ho'
    · intro s' hs'
      rcases hc.liveIndexed s' hs' with (⟨k, hk⟩ | ⟨o', ho'⟩) | ⟨hd, hnh⟩
      · exact Or.inl (Or.inl ⟨k, hk⟩)
      · by_cases he : o' = o
        · subst he; rw [hAt] at ho'; cases ho'
          exact Or.inr ⟨by simp, hNotHead⟩
        · exact Or.inl (Or.inr ⟨o', by simp only []; rw [upd_ne _ _ he]; exact ho'⟩)
      · refine Or.inr ⟨?_, hnh⟩
        by_cases he : s' = s
        · subst he; simp
        · simp only []; rw [upd_ne _ _ he]; exact hd
  | commitFails t hOpen => exact ⟨hc, hp⟩
  | commitAdvance t r P N x v k fo hOpen hRef hFresh hMat hFree =>
    exact inv_of_prune (core_advance hc hOpen hRef hFresh hMat hFree)
  | commitDiverge t r P N x v k fo hOpen hRef hFresh hMat hFree =>
    refine inv_of_prune (core_register_new hc hOpen hRef hFresh ?_ ⟨P, hMat⟩ ?_ ?_)
    · intro o' s ho'
      refine Or.inl (fun he => ?_); subst he; rw [hFree] at ho'; cases ho'
    · intro y
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]; exact hc.matExact k P y hMat
    · intro s _ _ o' ho' he; subst he; rw [hFree] at ho'; cases ho'
  | commitMoveOv t r P N x v o hOpen hRef hFresh hOv hAlone =>
    refine inv_of_prune (core_register_new hc hOpen hRef hFresh ?_ (hc.baseLive o P hOv) ?_ ?_)
    · intro o' s ho'
      by_cases he : o' = o
      · subst he; rw [hOv] at ho'; cases ho'; exact Or.inr rfl
      · exact Or.inl he
    · intro y
      have hr := hc.ovExact o P y hOv
      simp only [ovRead] at hr
      by_cases hy : y = x
      · subst hy; simp
      · simp only [upd_ne _ _ hy]; exact hr
    · intro s hl _ o' ho' he
      subst he; rw [hOv] at ho'; cases ho'; exact hAlone hl
  | commitCopyOv t r P N x v o fo hOpen hRef hFresh hOv hFree =>
    refine inv_of_prune (core_register_new hc hOpen hRef hFresh ?_ (hc.baseLive o P hOv) ?_ ?_)
    · intro o' s ho'
      refine Or.inl (fun he => ?_); subst he; rw [hFree] at ho'; cases ho'
    · intro y
      have hr := hc.ovExact o P y hOv
      simp only [ovRead] at hr
      by_cases hy : y = x
      · subst hy; simp
      · simp only [upd_ne _ _ hy]; exact hr
    · intro s _ _ o' ho' he; subst he; rw [hFree] at ho'; cases ho'

theorem reachable_inv {s₀ : Snap} {main : Ref} {k₀ : Key} {row : Sym → Nat}
    {st : S Snap Key Ov Sym Pin Ref} (h : Reachable s₀ main k₀ row st) : Inv st := by
  induction h with
  | init => exact inv_init s₀ main k₀ row
  | step _ hs ih => exact step_inv ih hs

/-! ## The headline properties -/

variable {s₀ : Snap} {main : Ref} {k₀ : Key} {row : Sym → Nat} {st : S Snap Key Ov Sym Pin Ref}

/-- Every surviving overlay points to a live materialized base. -/
theorem overlay_base_live (h : Reachable s₀ main k₀ row st) (o : Ov) (s : Snap)
    (ho : st.ovSnap o = some s) : ∃ s', st.matSnap (st.ovBase o) = some s' :=
  (reachable_inv h).1.baseLive o s ho

/-- No overlay outlives the last ref HEAD / pin at its snapshot. -/
theorem no_orphan_overlay (h : Reachable s₀ main k₀ row st) (o : Ov) (s : Snap)
    (ho : st.ovSnap o = some s) : live st s :=
  (reachable_inv h).2.ovLive o s ho

/-- Every index answers reads exactly like its snapshot's ground truth. -/
theorem reads_exact (h : Reachable s₀ main k₀ row st) :
    (∀ k s x, st.matSnap k = some s → st.matRows k x = st.truth s x) ∧
    (∀ o s x, st.ovSnap o = some s → ovRead st o x = st.truth s x) :=
  ⟨(reachable_inv h).1.matExact, (reachable_inv h).1.ovExact⟩

/-- An open tx (whatever commits of it failed) keeps its pin. -/
theorem failed_commit_keeps_pin (h : Reachable s₀ main k₀ row st) (t : Pin)
    (ho : st.txOpen t = true) : ∃ s, st.pins t = some s :=
  (reachable_inv h).1.keepsPin t ho

/-- No commit ever built an overlay its own step discarded. -/
theorem no_throwaway_overlay (h : Reachable s₀ main k₀ row st) : st.throwaway = 0 :=
  (reachable_inv h).1.noThrowaway

/-- Every ref HEAD is indexed; every pinned snapshot is indexed unless its pin-only overlay was
dropped for size. -/
theorem live_indexed (h : Reachable s₀ main k₀ row st) (s : Snap) (hs : live st s) :
    indexed st s ∨ (st.dropped s = true ∧ ¬ isHead st s) :=
  (reachable_inv h).1.liveIndexed s hs

theorem heads_indexed (h : Reachable s₀ main k₀ row st) (s : Snap) (hs : isHead st s) :
    indexed st s :=
  ((reachable_inv h).1.liveIndexed s (Or.inl hs)).resolve_right (fun hd => hd.2 hs)

end

end SACE.PinnedIndexes
