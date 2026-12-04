#!/usr/bin/env bash
# Runs the fast, exhaustive SACE formal verification suite.
#
# Usage: ./check.sh             all models (gc, memory, sync, delta, slice, extract, dag, rust, authoring, polyglot, scale, rscale, fidelity, ntx, dpool, twr, onboard, merge_res, git_provenance, promote, offlock_tx_staging, merge, commit, warnings)
#        ./check.sh commit      Model 1: language-agnostic commit protocol
#        ./check.sh merge       Model 2: N-way causal DAG branch merge
#        ./check.sh gc          Model 3: snapshot pinning, named refs, guarded delete_ref & offline GC
#        ./check.sh warnings    Model 4: piggybacked stale warnings
#        ./check.sh slice       Model 8: PR-ready git bridge (stacked slices + surgical export)
#        ./check.sh extract     Model 9: refs/contract re-extraction on every staged write
#        ./check.sh dag         Model 10: workspace crate DAG, purity boundary & impact-scoped tests
#        ./check.sh rust        Model 11: 3-tier Rust validator (RA filter + direct rustc + cargo)
#        ./check.sh authoring   Model 12: authoring lifecycle (containers/symbols/imports/members) + sandboxed run_tests
#        ./check.sh polyglot    Model 13: polyglot router, cross-language contracts & O(k) body FTS5 index
#        ./check.sh scale       Model 14: barrel/alias resolution, atomic rename_symbol, sparse overlay run_tests & O(k) search FTS
#        ./check.sh rscale      Model 15: Rust adapter scale & safety (grouped CrateIndex, cycle-safe globs, multi-workspace, mirror +x, tracked target/, inline mod + cfg(test), watchdog)
#        ./check.sh fidelity    Model 16: minimal-slice validation, lossless projection, test edges/deleted-file/cache, baseline-delta TS2307, empty-tx guard
#        ./check.sh ntx         Model 17: networked tx server (lease-backed txs + reaper, idempotent retry, lock-free Phase 1 + Phase 2 CAS, failed-commit survival, staged-read overlay)
#        ./check.sh dpool       Model 18: VM delta bundles (snapshot/tx equivalence, safe atomic apply, tx-owner ACL) + SQLite WAL ReadPool (pinned reads, lock order)
#        ./check.sh twr         Model 19: passthrough text containers (routing priority, fail-closed, atomic mixed commits, lossless) + warm per-slot CARGO_TARGET_DIR isolation
#        ./check.sh onboard     Model 20: dynamic POST /v1/repos onboarding (atomic registry.json + live reload, undisturbed open txs, fail-closed import, 409 dup, Admin RBAC)
#        ./check.sh merge_res   Model 21: N-way merge with manual conflict resolutions (no silent drop, no extraneous override, validated, orthogonal edits kept)
#        ./check.sh git_provenance Model 22: export -> GitHub squash/rebase merge -> re-import provenance (no false self-conflict, fail-closed on human edit, no local clobber)
#        ./check.sh promote        Model 23: atomic live adapter promotion (byte-exact gate, fail-closed, journaled crash recovery, MVCC tx safety, admin RBAC)
#        ./check.sh offlock_tx_staging Model 24: off-lock tx staging & preview (per-tx Mutating/Committing guard, no lost writes, no resurrection, cross-tx progress, pure preview)
#        ./check.sh durable_tx_restart Model 25: crash-durable monotonic tx_id, (agent, session) ownership, durable staged ops, stateless HMAC sessions, idempotent commits (#99)
#        ./check.sh remote_worker_pool Model 26: supervised sidecars & remote compiler/test worker pool (fail-closed, generation fencing, scratch isolation, crash respawn) (#100)
#        ./check.sh server_scheduler_lanes Model 27: 3-lane scheduler & weighted MemoryBudget admission control (bounded RAM, exclusive slots, zero fast-lane HOL, clean idle) (#101)
#        ./check.sh group_commit_bisect Model 28: pre-commit bisecting group commit (soundness, zero reverts, MVCC serializability, bad-peer isolation) (#102)
#        ./check.sh rebase_tx_rank_shift Model 29: rebase_tx mid-container rank-shift & body conflict safety (#63)
#        ./check.sh adapter_residency Model 30: lazy adapter residency and single-flight repository open (#173)
#        ./check.sh policy_gate Model 31: repository policy at commit and after rebase (#202)
#        ./check.sh sgp_pipeline Model 32: SGP pipeline isolation, cleanup, and bounded rebase (#201)
#        ./check.sh warm_sandbox_pool Model 33: shared warm sandbox pool, dynamic slot cap + eviction, delta-reset isolation (#216, #211)
#        ./check.sh scratch_gc  Model 34: dead-PID & stale scratch / cargo-target GC (#231)
#        ./check.sh git_export_safety Model 35: Git bridge export safety: receipt ordering, owner-guarded branch isolation, off-lock network Git (#219)
#        ./check.sh test_gate   Model 36: fail-closed transactional test gate for queued run_tests (durable gate, tested-snapshot precondition, atomic clear) (#241)
#        ./check.sh blob_gc     Model 37: safe GC of content-addressed upload blobs (lease gate vs sweep, grace period, no dangling reference) (#181)
#        ./check.sh pinned_indexes Model 38: pinned-base SQLite HEAD index lifecycle & overlay reuse (atomic own-pin release, shared pin overlay, prune on unpin) (#284)
#        ./check.sh traces     regenerate ITF fixtures and replay them in Rust
#        ./check.sh itf        fresh unscripted Quint ITF commit traces (random seeds) replayed in Rust (ITF_SEEDS, ITF_STEPS)
#
# Check kinds:
#   holds      exhaustive TLC invariant check (must be [ok])
#   bug        planted bug check (must be [violation])
#   obs        reachability witness via --observation (stops on first match)
#   sim        high-N randomized stress test via `quint run` (must be [ok])
set -u
cd "$(dirname "$0")"
mkdir -p logs
failed=0
which="${1:-all}"
start_all=$(date +%s)

# tlc <file> <label> <module> <invariants...> <expected: ok|violation> [temporal]
tlc() {
  local file="$1" label="$2" module="$3" props="$4" expected="$5" kind="${6:-invariants}"
  local log="logs/${file%.qnt}-${module}-${props// /+}.log"
  local t0=$(date +%s)
  # shellcheck disable=SC2086
  npx quint verify "$file" --main "$module" "--$kind" $props --backend tlc >"$log" 2>&1
  local t1=$(date +%s)
  local got="error"
  grep -q '^\[ok\]' "$log" && got="ok"
  grep -q '^\[violation\]' "$log" && got="violation"
  local states
  states=$(grep -o '[0-9]* distinct states found' "$log" | tail -1 | grep -o '^[0-9]*')
  local mark="PASS"
  if [ "$got" != "$expected" ]; then mark="FAIL"; failed=1; fi
  printf '%-4s  %-52s %-9s %9s states  %3ds\n' "$mark" "$label" "$got" "${states:-?}" "$((t1 - t0))"
}

# sim <file> <label> <module> <invariant> <samples> <steps> <expected: ok|violation>
sim() {
  local file="$1" label="$2" module="$3" inv="$4" samples="$5" steps="$6" expected="$7"
  local log="logs/sim-${file%.qnt}-${module}.log"
  local t0=$(date +%s)
  npx quint run "$file" --main "$module" --invariant "$inv" --max-samples "$samples" --max-steps "$steps" >"$log" 2>&1
  local t1=$(date +%s)
  local got="error"
  grep -q '^\[ok\]' "$log" && got="ok"
  grep -q '^\[violation\]' "$log" && got="violation"
  local mark="PASS"
  if [ "$got" != "$expected" ]; then mark="FAIL"; failed=1; fi
  printf '%-4s  %-52s %-9s %9s traces  %3ds\n' "$mark" "$label" "$got" "$samples" "$((t1 - t0))"
}

# obs <file> <label> <module> <observation>
obs() {
  local file="$1" label="$2" module="$3" prop="$4"
  local log="logs/obs-${file%.qnt}-${module}-${prop}.log"
  local t0=$(date +%s)
  # Reachability: check invariant `not(<prop>)` via fast simulation (or TLC) — violation means reachable!
  npx quint run "$file" --main "$module" --invariant "not($prop)" --max-samples 5000 --max-steps 15 >"$log" 2>&1
  local t1=$(date +%s)
  local got="unreachable"
  grep -q '^\[violation\]' "$log" && got="reached"
  local mark="PASS"
  if [ "$got" != "reached" ]; then mark="FAIL"; failed=1; fi
  printf '%-4s  %-52s %-9s %16s  %3ds\n' "$mark" "$label" "$got" "" "$((t1 - t0))"
}

check_gc() {
  local f=gc.qnt
  echo "#### Model 3: snapshot pinning, named refs, guarded delete_ref & GC ($f)"
  tlc $f "real: ref/tx-base/target-ref/main safety + reclaim (exhaustive)" real "noDanglingRef noDanglingTxBase openTxTargetRefExists mainExists sweepReclaimsNonRoots deletedHeadReclaimable" ok
  tlc $f "bug: no tx pin              -> dangling tx base"     bugNoTxPin    "noDanglingTxBase"               violation
  tlc $f "bug: unpin before pin       -> dangling tx base"     bugUnpinFirst "noDanglingTxBase"               violation
  tlc $f "bug: delete ref w/ open tx  -> tx targets missing ref" bugDeleteRefWithOpenTx "openTxTargetRefExists" violation
  tlc $f "bug: delete ref w/ open tx  -> pins hide it from txBase" bugDeleteRefWithOpenTx "noDanglingTxBase"   ok
  tlc $f "bug: delete main            -> main missing"         bugDeleteMain "mainExists"                     violation
  obs $f "reachable: GC reclaims unpinned old snapshots"       real          "obsReclaimed"
  obs $f "reachable: GC reclaims a deleted branch's head"      real          "obsDeletedBranchReclaimed"
  echo
}

check_merge() {
  local f=merge.qnt
  echo "#### Model 2: N-way causal DAG branch merge ($f)"
  tlc $f "real3 (3-way + criss-cross): all 6 properties"       real3 "allBranchesSound noSilentOverwrite dominanceNoFalseConflict mergeIsIdempotent seqMonotonic boundedAncestryExact" ok
  sim $f "sim6 (6-way merges + criss-cross, stress test)"      sim6  "allBranchesSound and noSilentOverwrite and dominanceNoFalseConflict and mergeIsIdempotent and seqMonotonic and boundedAncestryExact" 10000 18 ok
  tlc $f "bug: skip semantic check    -> unsound branch"       bugSkipSemantic   "allBranchesSound"         violation
  tlc $f "bug: last writer wins       -> silent overwrite"     bugLastWriterWins "noSilentOverwrite"        violation
  tlc $f "bug: ignore dominance       -> false conflict"       bugIgnoreDom      "dominanceNoFalseConflict" violation
  sim $f "real: imported provenance and inherited dangling refs" real3 "importedMergeRules" 1 1 ok
  sim $f "bug: ancestor considered despite restored provenance" bugIgnoreDom "importedMergeRules" 1 1 violation
  sim $f "bug: newly dangling reference accepted" bugSkipSemantic "importedMergeRules" 1 1 violation
  # Issue #26 DAG hardening: seq-bounded LCA, AllBasesAgree, target-first parents, first-parent FF, re-merge.
  sim $f "real: criss-cross / second-parent / revert-then-remerge" real3 "dagHardeningRules" 1 1 ok
  tlc $f "bug: seq pruning off by one -> wrong ancestry"   bugPruneOffByOne     "boundedAncestryExact" violation
  sim $f "bug: lowest-id base tie-break -> silent criss-cross" bugLowestBase "dagHardeningRules" 1 1 violation
  sim $f "bug: lowest-id parents[0]  -> target not first"  bugLowestFirstParent "dagHardeningRules" 1 1 violation
  sim $f "bug: any-ancestor fast-forward -> FP rewritten"  bugAncestorFf        "dagHardeningRules" 1 1 violation
  sim $f "bug: undone merge kept silently on re-merge"     bugKeepUndone        "dagHardeningRules" 1 1 violation
  sim $f "bug: lb first parent -> multi-commit revert missed" bugLbFirstParent   "dagHardeningRules" 1 1 violation
  # Issue #280: layout vs content, intra-body line merge, deletion resolutions, import merge.
  sim $f "real: rank/content split, line merge, delete res, imports" real3 "contentRankRules" 1 1 ok
  sim $f "bug: rank shift treated as content -> false conflict"  bugRankAsContent      "contentRankRules" 1 1 violation
  sim $f "bug: no intra-body line merge -> false conflict"       bugNoLineMerge        "contentRankRules" 1 1 violation
  sim $f "bug: blind import union -> duplicate statement"        bugUnionImports       "contentRankRules" 1 1 violation
  sim $f "bug: deletion unresolvable -> forced resurrection"     bugNoDeleteResolution "contentRankRules" 1 1 violation
  obs $f "reachable: N-way merge lands"                        sim6  "obsMerged"
  obs $f "reachable: 3-way merge commit created"               sim6  "obsThreeWayMerge"
  obs $f "reachable: 4-way+ merge commit created"              sim6  "obsFourWayMerge"
  echo
}

check_commit() {
  local f=commit.qnt
  echo "#### Model 1: language-agnostic commit protocol ($f)"
  tlc $f "realSound: core + full adapter soundness + tx survival" realSound "coreInvariants mainIsSound rejectedTxSurvives" ok
  tlc $f "realDynamic: unconditional core invariants"          realDynamic "coreInvariants"             ok
  sim $f "simLarge (4 agents, 6 commits, stress test)"         simLarge    "coreInvariants and mainIsSound" 10000 25 ok
  tlc $f "bug: skip type-check        -> unsound main"         bugSkipTypeCheck    "mainIsSound"    violation
  tlc $f "bug: skip impacted check    -> unsound main"         bugSkipImpacted     "mainIsSound"    violation
  tlc $f "bug: skip conflict check    -> lost update"          bugSkipConflict     "coreInvariants" violation
  tlc $f "bug: skip scope check       -> duplicate name"       bugSkipScope        "coreInvariants" violation
  tlc $f "bug: scope counts own       -> needless reject"      bugScopeCountsOwn   "coreInvariants" violation
  tlc $f "bug: scope ignores parent   -> needless reject (#278)" bugScopeIgnoresParent "coreInvariants" violation
  tlc $f "bug: scope skips members    -> dup in one parent (#278)" bugScopeSkipsMembers "coreInvariants" violation
  tlc $f "bug: skip callee check      -> contract skew"        bugSkipCallee       "mainIsSound"    violation
  tlc $f "bug: callee ignores name/ctr -> shadowed/moved"      bugCalleeNoNameCtr  "mainIsSound"    violation
  tlc $f "bug: skip caller check      -> contract skew"        bugSkipCaller       "mainIsSound"    violation
  tlc $f "bug: trust old check        -> lands unchecked"      bugTrustOldCheck    "mainIsSound"    violation
  tlc $f "bug: skip derived contract  -> stale inferred type"  bugSkipDerived      "mainIsSound"    violation
  tlc $f "bug: skip structural parent -> broken implements"    bugSkipStructParent "mainIsSound"    violation
  tlc $f "bug: blind phase2 reorder   -> broken init order"    bugBlindReorder     "mainIsSound"    violation
  tlc $f "bug: drop tx on reject      -> rejected tx lost"     bugDropTxOnReject   "rejectedTxSurvives" violation
  # Exhaustive TLC witnesses: rejected txs stay open until abort (#213), so random
  # simulation reaches multi-commit witnesses only some of the time.
  tlc $f "reachable: commit lands" realSound "not(obsLanded)" violation
  tlc $f "reachable: both c1 & c2 created" realSound "not(obsBothCreated)" violation
  tlc $f "reachable: same name in different namespaces" realSound "not(obsSameNameDiffNs)" violation
  tlc $f "reachable: same name under different parents (#278)" realSound "not(obsSameNameDiffParent)" violation
  tlc $f "reachable: symbol moved between containers" realSound "not(obsMoved)" violation
  tlc $f "reachable: derived contract propagated" realSound "not(obsDerived)" violation
  tlc $f "reachable: interactive rebase_tx" realSound "not(obsRebased)" violation
  echo
}

check_warnings() {
  local f=warnings.qnt
  echo "#### Model 4: piggybacked stale warnings ($f)"
  tlc $f "real: never ahead, never silently stale, no dupes"   real "serverNeverAhead neverSilentlyStale neverShownTwice" ok
  tlc $f "bug: mark overflow as shown -> silently stale"       bugMarkOverflow "neverSilentlyStale" violation
  tlc $f "bug: no warnings on reads   -> silently stale"       bugNoWarnOnRead "neverSilentlyStale" violation
  tlc $f "bug: never mark as shown    -> shown twice"          bugNeverMark    "neverShownTwice"    violation
  echo
}

check_memory() {
  local f=memory.qnt
  echo "#### Model 5: memory efficiency, bounded cache & exact GC ($f)"
  tlc $f "real: bounded RAM, safe eviction, O(k) alloc, exact GC" real "ramWithinBudget evictionSafe incrementalAllocBound noLeakedPinsAndExactGC" ok
  tlc $f "bug: unbounded cache        -> RAM budget exceeded"     bugUnboundedCache    "ramWithinBudget"        violation
  tlc $f "bug: clone full snapshot    -> RAM budget exceeded"     bugCloneFullSnapshot "ramWithinBudget"        violation
  tlc $f "bug: copy all blobs         -> O(N) alloc exceeded"     bugCopyAllBlobs      "incrementalAllocBound"  violation
  tlc $f "bug: leak pin on abort      -> leaked GC pin"           bugLeakPinOnAbort    "noLeakedPinsAndExactGC" violation
  obs $f "reachable: GC reclaims old snapshots"                   real                 "obsReclaimed"
  echo
}

check_sync() {
  local f=sync.qnt
  echo "#### Model 6: careful synchronization (overlay, slice, fail-closed, export) ($f)"
  tlc $f "real: incremental refs match full import" partial_link_real "invPartialLinksMatchFullImport" ok
  tlc $f "bug: skip child linker -> unresolved ref" partial_link_bug_skip_child "invPartialLinksMatchFullImport" violation
  tlc $f "bug: keep deleted files -> stale resolved ref" partial_link_bug_stale_context "invPartialLinksMatchFullImport" violation
  tlc $f "real: partial sync retains a file's ID ownership" sync_ownership_real "invRetainedOwner" ok
  tlc $f "bug: accept a collision -> replaced owner" sync_ownership_bug_accept_collision "invRetainedOwner" violation
  tlc $f "bug: drop a skipped file -> lost owner" sync_ownership_bug_drop_skipped "invRetainedOwner" violation
  tlc $f "real: no torn overlay/export, no stale shadow/skew, fail-closed" sync_real "invAll" ok
  tlc $f "bug: under-slice 2-hop dep  -> slice skew"         sync_bug_under_slice  "invNoUnderSliceSkew"   violation
  tlc $f "bug: stale overlay file     -> stale shadowing"    sync_bug_stale_shadow "invNoStaleShadow"      violation
  tlc $f "bug: unlocked overlay race  -> torn overlay read"  sync_bug_unlocked_race "invNoTornOverlay"     violation
  tlc $f "bug: fail-open config err   -> silent approval"    sync_bug_fail_open    "invFailClosedCompiler" violation
  tlc $f "bug: unpinned export        -> torn disk export"   sync_bug_torn_export  "invNoTornExport"       violation
  obs $f "reachable: clean synchronized validation finishes" sync_real             "cleanSyncCompleted"
  echo
}

check_delta() {
  local f=delta.qnt
  echo "#### Model 7: O(k) delta snapshots, materialized HEAD indexes & delta-GC ($f)"
  tlc $f "real: delta == full, coherent HEAD/edges, delta-GC safe, O(k)" delta_real "invAll" ok
  tlc $f "bug: stale HEAD index       -> index divergence"               delta_bug_stale_head_idx "invHeadIndexCoherent" violation
  tlc $f "bug: stale reverse edges    -> missed callers"                 delta_bug_stale_edges    "invHeadIndexCoherent" violation
  tlc $f "bug: GC drops delta parent  -> dangling delta chain"           delta_bug_gc_parent      "invDeltaGcSafe"       violation
  tlc $f "bug: wrong delta precedence -> parent overwrites child"        delta_bug_wrong_order    "invDeltaEqualsFull"   violation
  tlc $f "bug: delete_ref eager purge -> dangling delta chain"           delta_bug_delete_ref_purge "invDeltaGcSafe"     violation
  obs $f "reachable: GC reclaims old snapshots after base compaction"    delta_real               "obsReclaimed"
  obs $f "reachable: GC reclaims a deleted branch's head"                delta_real               "obsDeletedBranchReclaimed"
  echo
}

check_slice() {
  local f=slice.qnt
  echo "#### Model 8: PR-ready git bridge — stacked PR slices & surgical export ($f)"
  tlc $f "real: closed slices, complete stack, ordered, surgical == proj" slice_real "invAll" ok
  tlc $f "bug: 1-hop closure          -> dangling transitive dep"  bugUnderClosedSlice    "invSliceClosed"   violation
  tlc $f "bug: drop untouched symbols -> lost verbatim code"       bugDropUntouchedSymbol "invSurgicalEquiv" violation
  tlc $f "bug: reverse stack order    -> branch 1 not closed"      bugReverseStackOrder   "invStackOrder"    violation
  obs $f "reachable: >= 2-slice stack materialized"               slice_real             "obsMultiSliceStack"
  echo
}

check_extract() {
  local f=extract.qnt
  echo "#### Model 9: re-extract refs & contract on every staged write ($f)"
  tlc $f "real: main sound, stored refs/contract match bodies"  extract_real           "invMainSound invCacheConsistent" ok
  tlc $f "bug: skip refs extract      -> new call invisible"      bugSkipRefExtract      "invMainSound"                    violation
  tlc $f "bug: skip contract extract  -> sig change invisible"    bugSkipContractExtract "invMainSound"                    violation
  obs $f "reachable: newly added call lands when compatible"     extract_real           "obsNewCallLanded"
  obs $f "reachable: signature change lands"                     extract_real           "obsSigChangeLanded"
  obs $f "reachable: new call + later signature change both land" extract_real          "obsNewCallThenSigChange"
  obs $f "reachable: stale commit re-checked & rejected"         extract_real           "obsStaleRejected"
  echo
}

check_dag() {
  local f=workspace_dag.qnt
  echo "#### Model 10: workspace crate DAG, purity boundary & impact-scoped tests ($f)"
  tlc $f "real: acyclic DAG, pure core, sound inc-check & tests" dag_real                                  "invAll"                   ok
  tlc $f "bug: cycle in crate graph   -> cycle detected"         dag_bug_cycle                             "invAcyclicDag"            violation
  tlc $f "bug: pure crate imports I/O -> purity broken"          dag_bug_pure_imports_io                   "invPureBoundary"          violation
  tlc $f "bug: skip downstream check  -> broken main"            dag_bug_skip_downstream_on_contract_break "invIncrementalCheckSound" violation
  tlc $f "bug: test edited crate only -> missed failure"         dag_bug_tests_edited_only                 "invImpactTestsSound"      violation
  tlc $f "real: suite scope keeps every required test"           suite_scope_real                          "invSuiteScopeSound"       ok
  tlc $f "bug: scope drops out-of-scope test -> missed test"     suite_scope_bug_drop_outside              "invSuiteScopeSound"       violation
  obs $f "reachable: single-crate edit lands"                    dag_real                                  "obsSingleCrateLanded"
  obs $f "reachable: contract change lands with fixup"           dag_real                                  "obsContractChangeLanded"
  obs $f "reachable: cascading contract change lands"            dag_real                                  "obsCascadeLanded"
  obs $f "reachable: broken proposal rejected"                   dag_real                                  "obsRejected"
  obs $f "reachable: two contract changes in sequence"           dag_real                                  "obsTwoContractChanges"
  echo
}

check_rust_validator() {
  local f=rust_validator.qnt
  echo "#### Model 11: 3-tier Rust validator — warm RA filter, direct rustc, cargo fallback ($f)"
  tlc $f "real: no stale diag, exact overlay, sound, bounded" rust_real "invAll" ok
  tlc $f "bug: stale RA version       -> stale diagnostic used" rust_bug_accept_stale_ra_version "invNoStaleDiagnostics"      violation
  tlc $f "bug: stale RA version       -> still sound" rust_bug_accept_stale_ra_version "invSoundCertification" ok
  tlc $f "bug: skip overlay cleanup   -> leaked edit in overlay"  rust_bug_skip_vfs_cleanup        "invOverlayMatchesSnapshot"  violation
  tlc $f "bug: skip overlay cleanup   -> still sound"             rust_bug_skip_vfs_cleanup        "invSoundCertification"      ok
  tlc $f "bug: stale rustc flags      -> incoherent direct rustc" rust_bug_stale_rustc_flags       "invDirectRustcCoherent"     violation
  tlc $f "bug: RA certifies borrowck  -> unsound accept"          rust_bug_ra_certifies_borrowck   "invSoundCertification"      violation
  tlc $f "bug: RA certifies borrowck  -> fault handling intact"   rust_bug_ra_certifies_borrowck   "invFailClosedOnDaemonFault" ok
  tlc $f "bug: fail open on RA crash  -> approved on fault"       rust_bug_fail_open_on_ra_crash   "invFailClosedOnDaemonFault" violation
  tlc $f "bug: fail open on RA crash  -> overlays still exact"    rust_bug_fail_open_on_ra_crash   "invOverlayMatchesSnapshot"  ok
  tlc $f "bug: unbounded VFS leak     -> memory/process bound"    rust_bug_unbounded_vfs_leak      "invMemoryAndProcessBounded" violation
  tlc $f "bug: unbounded VFS leak     -> still sound"             rust_bug_unbounded_vfs_leak      "invSoundCertification"      ok
  obs $f "reachable: direct rustc fast hit (no cargo)"            rust_real "obsDirectRustcFastHit"
  obs $f "reachable: dep change invalidates + refreshes flags"    rust_real "obsFlagInvalidatedAndRefreshed"
  obs $f "reachable: warm RA fast-rejects a type error"           rust_real "obsRaFastReject"
  obs $f "reachable: RA Clean on borrowck, rustc rejects"         rust_real "obsBorrowckCaughtByRustc"
  obs $f "reachable: RA crash escalates, respawns cleanly"        rust_real "obsRaCrashRecovered"
  obs $f "reachable: RA recycled at RSS budget"                   rust_real "obsRaRecycledAtRssBudget"
  echo
}

check_authoring() {
  local f=authoring.qnt
  echo "#### Model 12: authoring lifecycle (containers, symbols, imports, members) + sandboxed run_tests ($f)"
  tlc $f "real: no ghosts, exact members, unique, imports, safe tests" authoring_real "invAll" ok
  tlc $f "real (move-in config): all 6 invariants"            authoring_real_move "invAll" ok
  tlc $f "bug: skip live-ctr guard    -> symbol in deleted ctr"   authoring_bug_skip_live_ctr_guard   "invNoGhostContainers"    violation
  tlc $f "bug: skip live-ctr guard    -> members still exact"     authoring_bug_skip_live_ctr_guard   "invMembersExact"         ok
  tlc $f "bug: overwrite members      -> sibling dropped"         authoring_bug_overwrite_members     "invMembersExact"         violation
  tlc $f "bug: overwrite members      -> no ghosts, imports ok"   authoring_bug_overwrite_members     "invNoGhostContainers invImportsSound invDeleteContainerEmpty" ok
  tlc $f "bug: skip path uniqueness   -> duplicate path"          authoring_bug_skip_path_uniqueness  "invUniquePathsAndScopes" violation
  tlc $f "bug: skip path uniqueness   -> members/ghosts intact"   authoring_bug_skip_path_uniqueness  "invNoGhostContainers invMembersExact invImportsSound" ok
  tlc $f "bug: skip import staleness  -> missing import"          authoring_bug_skip_import_staleness "invImportsSound"         violation
  tlc $f "bug: skip import staleness  -> structure intact"        authoring_bug_skip_import_staleness "invNoGhostContainers invMembersExact invUniquePathsAndScopes" ok
  tlc $f "bug: delete non-empty ctr   -> deleted with live sym"   authoring_bug_delete_nonempty_ctr   "invDeleteContainerEmpty" violation
  tlc $f "bug: delete non-empty ctr   -> ghost symbol"            authoring_bug_delete_nonempty_ctr   "invNoGhostContainers"    violation
  tlc $f "bug: delete non-empty ctr   -> paths/imports intact"    authoring_bug_delete_nonempty_ctr   "invUniquePathsAndScopes invImportsSound" ok
  tlc $f "bug: unpinned test sandbox  -> unsafe sandbox"          authoring_bug_unpinned_test_sandbox "invTestSandboxSafe"      violation
  tlc $f "bug: unpinned test sandbox  -> pin not held"            authoring_bug_unpinned_test_sandbox "invTestPinHeld"          violation
  tlc $f "bug: unpinned test sandbox  -> GC-reclaimed read"       authoring_bug_unpinned_test_sandbox "invTestExactOverlay"     violation
  tlc $f "bug: unpinned test sandbox  -> leak on timeout"         authoring_bug_unpinned_test_sandbox "invTestNoLeaks"          violation
  tlc $f "bug: unpinned test sandbox  -> repo + authoring intact" authoring_bug_unpinned_test_sandbox "invTestNoRepoMutation invNoGhostContainers invMembersExact invImportsSound" ok
  obs $f "reachable: concurrent creates in same ctr both land"   authoring_real "obsConcurrentCreatesSameContainer"
  obs $f "reachable: new ctr + new symbol commit atomically"     authoring_real "obsCreateContainerAndSymbolAtomic"
  obs $f "reachable: ctr emptied and cleanly deleted"            authoring_real "obsDeleteContainerClean"
  obs $f "reachable: import removal rejects stale edit"          authoring_real "obsImportRemovalRejectsStaleEdit"
  obs $f "reachable: run_tests on staged tx, sandbox cleaned"    authoring_real "obsRunTestsOnStagedTx"
  obs $f "reachable: run_tests timeout, sandbox + pin cleaned"   authoring_real "obsRunTestsTimeoutCleaned"
  obs $f "reachable: concurrent move-in caught at Phase 2"     authoring_real_move "obsMoveInCaught"
  echo
}

check_polyglot() {
  local f=polyglot.qnt
  echo "#### Model 13: polyglot router, cross-language contracts & O(k) body FTS5 index ($f)"
  tlc $f "real: fail-closed, cross-lang sound, local sound, FTS exact/O(k)" polyglot_real "invAll" ok
  tlc $f "bug: unknown lang fail-open -> unregistered lang on main" polyglot_bug_unknown_lang_fail_open "invRouterFailClosed" violation
  tlc $f "bug: unknown lang fail-open -> contracts/local/FTS intact" polyglot_bug_unknown_lang_fail_open "invCrossLangSound invCrossLangNoDangling invLocalSound invBodyFtsExact invBodyFtsIncrementalBound" ok
  tlc $f "bug: skip cross-lang check  -> broken TS consumer"     polyglot_bug_skip_cross_lang_check  "invCrossLangSound"      violation
  tlc $f "bug: skip cross-lang check  -> router/local/FTS intact" polyglot_bug_skip_cross_lang_check "invRouterFailClosed invLocalSound invBodyFtsExact invBodyFtsIncrementalBound" ok
  tlc $f "bug: skip cross-lang impact -> race lands broken"      polyglot_bug_skip_cross_lang_impact "invCrossLangSound"      violation
  tlc $f "bug: skip cross-lang impact -> router/local/FTS intact" polyglot_bug_skip_cross_lang_impact "invRouterFailClosed invLocalSound invBodyFtsExact invBodyFtsIncrementalBound" ok
  tlc $f "bug: allow producer delete  -> dangling consumer"      polyglot_bug_allow_producer_delete  "invCrossLangNoDangling" violation
  tlc $f "bug: allow producer delete  -> unsound consumer"       polyglot_bug_allow_producer_delete  "invCrossLangSound"      violation
  tlc $f "bug: allow producer delete  -> router/local/FTS intact" polyglot_bug_allow_producer_delete "invRouterFailClosed invLocalSound invBodyFtsExact invBodyFtsIncrementalBound" ok
  tlc $f "bug: FTS skip delete        -> ghost hits"             polyglot_bug_fts_skip_delete        "invBodyFtsExact"        violation
  tlc $f "bug: FTS skip delete        -> router/contracts intact" polyglot_bug_fts_skip_delete       "invRouterFailClosed invCrossLangSound invCrossLangNoDangling invLocalSound invBodyFtsIncrementalBound" ok
  tlc $f "bug: FTS skip update        -> missed hits"            polyglot_bug_fts_skip_update        "invBodyFtsExact"        violation
  tlc $f "bug: FTS skip update        -> router/contracts intact" polyglot_bug_fts_skip_update       "invRouterFailClosed invCrossLangSound invCrossLangNoDangling invLocalSound invBodyFtsIncrementalBound" ok
  tlc $f "bug (extra): FTS full rebuild -> O(N), not O(k)"       polyglot_bug_fts_full_rebuild       "invBodyFtsIncrementalBound" violation
  tlc $f "bug (extra): FTS full rebuild -> still exact"          polyglot_bug_fts_full_rebuild       "invBodyFtsExact invCrossLangSound" ok
  obs $f "reachable: atomic Rust producer + TS consumer upgrade" polyglot_real "obsAtomicPolyglotUpgrade"
  obs $f "reachable: Rust-only breaking change rejected (TS)"    polyglot_real "obsBreakingBackendRejected"
  tlc $f "reachable (TLC, full model): concurrent race caught"  polyglot_real "not(obsConcurrentCrossLangRaceCaught)" violation
  obs $f "reachable: concurrent cross-lang race caught (Ph. 2)"  polyglot_race "obsConcurrentCrossLangRaceCaught"
  obs $f "reachable: unknown-language edit rejected"             polyglot_real "obsUnknownLangRejected"
  obs $f "reachable: FTS body edit t1 -> t2 exact"               polyglot_real "obsBodyFtsEditExact"
  obs $f "reachable: FTS delete leaves no ghost hit"             polyglot_real "obsBodyFtsDeleteNoGhost"
  echo
}

check_scale_discovery() {
  local f=scale_and_discovery.qnt
  echo "#### Model 14: barrel/alias resolution, atomic rename, sparse overlay run_tests & O(k) search FTS ($f)"
  tlc $f "real: barrels, rename, sparse overlay, search FTS, import wipe" scale_real "invAll" ok
  tlc $f "bug: skip barrel hops       -> 2-hop import dropped"   scale_bug_skip_barrel_hops "invBarrelResolutionSound" violation
  tlc $f "bug: skip barrel hops       -> other 5 intact"         scale_bug_skip_barrel_hops "invRenameAtomicSound invSparseOverlayIsolated invSearchFtsExact invSearchFtsIncrementalBound invImportWipeGuarded" ok
  tlc $f "bug: metadata-only rename   -> stale caller on main"   scale_bug_metadata_only_rename "invRenameAtomicSound" violation
  tlc $f "bug: metadata-only rename   -> other 5 intact"         scale_bug_metadata_only_rename "invBarrelResolutionSound invSparseOverlayIsolated invSearchFtsExact invSearchFtsIncrementalBound invImportWipeGuarded" ok
  tlc $f "bug: in-place hardlink write -> repo_root corrupted"   scale_bug_in_place_hardlink_write "invSparseOverlayIsolated" violation
  tlc $f "bug: in-place hardlink write -> other 5 intact"        scale_bug_in_place_hardlink_write "invBarrelResolutionSound invRenameAtomicSound invSearchFtsExact invSearchFtsIncrementalBound invImportWipeGuarded" ok
  tlc $f "bug: FTS stale on rename    -> ghost + missed hits"    scale_bug_search_fts_stale_on_rename "invSearchFtsExact" violation
  tlc $f "bug: FTS stale on rename    -> other 5 intact"         scale_bug_search_fts_stale_on_rename "invBarrelResolutionSound invRenameAtomicSound invSparseOverlayIsolated invSearchFtsIncrementalBound invImportWipeGuarded" ok
  tlc $f "bug: FTS full rebuild       -> O(N), not O(k)"         scale_bug_search_fts_full_rebuild "invSearchFtsIncrementalBound" violation
  tlc $f "bug: FTS full rebuild       -> other 5 intact"         scale_bug_search_fts_full_rebuild "invBarrelResolutionSound invRenameAtomicSound invSparseOverlayIsolated invSearchFtsExact invImportWipeGuarded" ok
  tlc $f "bug: unconfirmed import wipe -> imports cleared"       scale_bug_allow_unconfirmed_import_wipe "invImportWipeGuarded" violation
  tlc $f "bug: unconfirmed import wipe -> other 5 intact"        scale_bug_allow_unconfirmed_import_wipe "invBarrelResolutionSound invRenameAtomicSound invSparseOverlayIsolated invSearchFtsExact invSearchFtsIncrementalBound" ok
  obs $f "reachable: 2-hop barrel alias resolves to D"           scale_real "obsBarrelResolvedTwoHops"
  obs $f "reachable: unresolvable alias flagged in coverage"     scale_real "obsUnresolvedCoverageFlagged"
  obs $f "reachable: D + caller renamed atomically"              scale_real "obsAtomicRenameLanded"
  tlc $f "reachable (TLC, full model): stale caller rejected"    scale_real "not(obsConcurrentStaleCallerRejected)" violation
  obs $f "reachable: concurrent stale caller rejected (Ph. 2)"   scale_real "obsConcurrentStaleCallerRejected"
  obs $f "reachable: sparse run_tests replaces hardlink cleanly" scale_real "obsSparseOverlayTestedClean"
  obs $f "reachable: search_fts tracks rename old -> new"        scale_real "obsSearchFtsTracksRename"
  echo
}

check_rust_scale() {
  local f=rust_scale_and_safety.qnt
  local G="invGlobVisitBounded" R="invGlobResolutionExact" W="invMultiWorkspaceRoutingSound" M="invMirrorPreservesExecBits"
  local T="invTrackedTargetPreserved" I="invInlineModCallersComplete" C="invTestTargetsCheckedSound" O="invNoOrphanOnParentDeath"
  echo "#### Model 15: Rust scale & safety: grouped CrateIndex, cycle-safe globs, multi-workspace routing, mirror +x, tracked target/, inline mod scope + cfg(test), sidecar watchdog ($f)"
  tlc $f "real: all 8 invariants (exhaustive)"                  rscale_real "invAll" ok
  tlc $f "bug 1: no glob visited set   -> revisits, visits > |M|" rscale_bug_no_glob_visited "$G" violation
  tlc $f "bug 1: no glob visited set   -> other 7 intact"        rscale_bug_no_glob_visited "$R $W $M $T $I $C $O" ok
  tlc $f "bug (extra): group overwrite -> sibling item dropped"  rscale_bug_group_overwrite "$R" violation
  tlc $f "bug (extra): group overwrite -> other 7 intact"        rscale_bug_group_overwrite "$G $W $M $T $I $C $O" ok
  tlc $f "bug 2: walk from import root -> nested crate misrouted" rscale_bug_walk_from_import_root "$W" violation
  tlc $f "bug 2: walk from import root -> other 7 intact"        rscale_bug_walk_from_import_root "$G $R $M $T $I $C $O" ok
  tlc $f "bug (extra): any ws passes   -> broken ws lands"       rscale_bug_any_workspace_passes "$W" violation
  tlc $f "bug (extra): any ws passes   -> other 7 intact"        rscale_bug_any_workspace_passes "$G $R $M $T $I $C $O" ok
  tlc $f "bug (extra): ignore exclude  -> excluded crate to root" rscale_bug_ignore_ws_exclude "$W" violation
  tlc $f "bug (extra): ignore exclude  -> other 7 intact"        rscale_bug_ignore_ws_exclude "$G $R $M $T $I $C $O" ok
  tlc $f "bug 3: fs::write only        -> linker loses +x"       rscale_bug_mirror_write_only "$M" violation
  tlc $f "bug 3: fs::write only        -> other 7 intact"        rscale_bug_mirror_write_only "$G $R $W $T $I $C $O" ok
  tlc $f "bug 4: target/ dir skip      -> tracked source dropped" rscale_bug_target_dir_skip "$T" violation
  tlc $f "bug 4: target/ dir skip      -> other 7 intact"        rscale_bug_target_dir_skip "$G $R $W $M $I $C $O" ok
  tlc $f "bug 5a: inline mod no scope  -> test caller edge lost" rscale_bug_inline_mod_no_scope "$I" violation
  tlc $f "bug 5a: inline mod no scope  -> other 7 intact"        rscale_bug_inline_mod_no_scope "$G $R $W $M $T $C $O" ok
  tlc $f "bug 5a': ignore local glob   -> glob caller edge lost" rscale_bug_ignore_local_glob "$I" violation
  tlc $f "bug 5a': ignore local glob   -> other 7 intact"        rscale_bug_ignore_local_glob "$G $R $W $M $T $C $O" ok
  tlc $f "bug 5b: skip cfg(test)       -> test-only error lands" rscale_bug_skip_cfg_test "$C" violation
  tlc $f "bug 5b: skip cfg(test)       -> other 7 intact"        rscale_bug_skip_cfg_test "$G $R $W $M $T $I $O" ok
  tlc $f "bug 6: single-thread sidecar -> orphan after EOF"      rscale_bug_single_thread_sidecar "$O" violation
  tlc $f "bug 6: single-thread sidecar -> other 7 intact"        rscale_bug_single_thread_sidecar "$G $R $W $M $T $I $C" ok
  tlc $f "bug (extra): exit w/o cancel -> orphan child process"  rscale_bug_exit_without_cancel "$O" violation
  tlc $f "bug (extra): exit w/o cancel -> other 7 intact"        rscale_bug_exit_without_cancel "$G $R $W $M $T $I $C" ok
  obs $f "reachable: A <-> B glob cycle resolves, 2 visits"     rscale_real "obsGlobTwoCycleResolved"
  obs $f "reachable: A -> B -> C -> A resolves, 3 visits each"  rscale_real "obsGlobThreeCycleResolved"
  obs $f "reachable: glob diamond resolves, C popped once"       rscale_real "obsGlobDiamondResolved"
  obs $f "reachable: 2 siblings grouped in one module"           rscale_real "obsGroupedSiblings"
  obs $f "reachable: nested standalone crate -> own manifest"   rscale_real "obsNestedStandaloneRouted"
  obs $f "reachable: listed member crate -> root workspace"     rscale_real "obsAgentCrateRoutedToRoot"
  obs $f "reachable: excluded crate -> own manifest"             rscale_real "obsExcludedCrateOwnManifest"
  obs $f "reachable: multi-workspace commit lands"               rscale_real "obsMultiWorkspaceCommitLanded"
  obs $f "reachable: 1 broken of 2 workspaces -> rejected"       rscale_real "obsMultiWorkspaceBrokenRejected"
  obs $f "reachable: stale 0644 mirror regains +x"               rscale_real "obsStaleMirrorExecRepaired"
  obs $f "reachable: tracked src/target/*.rs imported+mirrored"  rscale_real "obsTrackedTargetIncluded"
  obs $f "reachable: ignored target/ artifact excluded"          rscale_real "obsIgnoredArtifactExcluded"
  obs $f "reachable: SACE_EXCLUDE honored on tracked file"       rscale_real "obsUserExcludeHonored"
  obs $f "reachable: rename_symbol via \`use super::*\`"         rscale_real "obsTestCallerRenamedViaGlob"
  obs $f "reachable: rename_symbol via \`super::helper\`"        rscale_real "obsTestCallerRenamedViaSuper"
  obs $f "reachable: partial rename caught by cfg(test)"         rscale_real "obsPartialRenameRejected"
  obs $f "reachable: test-only type error rejected"              rscale_real "obsTestTypeErrorRejected"
  obs $f "reachable: parent dies mid-job, clean exit"            rscale_real "obsParentDeathMidJobCleanExit"
  obs $f "reachable: job completes while parent lives"           rscale_real "obsJobCompleted"
  echo
}

check_fidelity_slice() {
  local f=fidelity_and_fast_slice.qnt
  local S="invMinimalSliceSound" P="invOrderPreservingProjection" T="invTestEdgesSound" D="invDeletedFileRoutedSound"
  local W="invWorkspaceCacheCoherent" B="invBaselineDeltaSound" E="invNoEmptyCommits" N="invNonEmptyCommitAccepted"
  echo "#### Model 16: fidelity & fast slice: minimal-slice validate_scoped, order-preserving projection, test edges + deleted-file routing + manifest cache, baseline-delta TS2307, empty-tx guard ($f)"
  tlc $f "real: all 8 invariants (exhaustive)"                   fs_real "invAll" ok
  tlc $f "real: composite test-edges + ws-cache invariant"       fs_real "invTestEdgesAndWorkspaceCacheSound" ok
  tlc $f "bug 1: drop dep_order        -> dependency unloaded"   fs_bug_drop_dep_order "$S" violation
  tlc $f "bug 1: drop dep_order        -> other 7 intact"        fs_bug_drop_dep_order "$P $T $D $W $B $E $N" ok
  tlc $f "bug (extra): one-hop slice   -> transitive dep lost"   fs_bug_one_hop_slice "$S" violation
  tlc $f "bug (extra): one-hop slice   -> other 7 intact"        fs_bug_one_hop_slice "$P $T $D $W $B $E $N" ok
  tlc $f "bug 2: hoist imports         -> sys.path import breaks" fs_bug_hoist_imports "$P" violation
  tlc $f "bug 2: hoist imports         -> other 7 intact"        fs_bug_hoist_imports "$S $T $D $W $B $E $N" ok
  tlc $f "bug (extra): sort mod decls  -> mod order lost"        fs_bug_sort_mod_decls "$P" violation
  tlc $f "bug (extra): sort mod decls  -> other 7 intact"        fs_bug_sort_mod_decls "$S $T $D $W $B $E $N" ok
  tlc $f "bug (extra): drop doc comments -> doc detached"        fs_bug_drop_doc_comments "$P" violation
  tlc $f "bug (extra): drop doc comments -> other 7 intact"      fs_bug_drop_doc_comments "$S $T $D $W $B $E $N" ok
  tlc $f "bug 3a: ignore tests/ crate name -> tests/ breaks"     fs_bug_ignore_tests_crate_name "$T" violation
  tlc $f "bug 3a: ignore tests/ crate name -> other 7 intact"    fs_bug_ignore_tests_crate_name "$S $P $D $W $B $E $N" ok
  tlc $f "bug (extra): cfg(test) mod x; unmarked -> err lands"   fs_bug_cfg_test_not_propagated "$T" violation
  tlc $f "bug (extra): cfg(test) mod x; unmarked -> other 7 intact" fs_bug_cfg_test_not_propagated "$S $P $D $W $B $E $N" ok
  tlc $f "bug (extra): route deleted via after -> dropped"       fs_bug_route_deleted_via_after "$D" violation
  tlc $f "bug (extra): route deleted via after -> other 7 intact" fs_bug_route_deleted_via_after "$S $P $T $W $B $E $N" ok
  tlc $f "bug 3b: cache key = path only -> stale workspace"      fs_bug_cache_key_path_only "$W" violation
  tlc $f "bug 3b: cache key = path only -> other 7 intact"       fs_bug_cache_key_path_only "$S $P $T $D $B $E $N" ok
  tlc $f "bug 4: TS2307 by code alone  -> new import masked"     fs_bug_baseline_code_only "$B" violation
  tlc $f "bug 4: TS2307 by code alone  -> other 7 intact"        fs_bug_baseline_code_only "$S $P $T $D $W $E $N" ok
  tlc $f "bug (extra): ignore touched  -> edited import masked"  fs_bug_baseline_ignore_touched "$B" violation
  tlc $f "bug (extra): ignore touched  -> other 7 intact"        fs_bug_baseline_ignore_touched "$S $P $T $D $W $E $N" ok
  tlc $f "bug (extra): ignore external -> internal TS2307 masked" fs_bug_baseline_ignore_external "$B" violation
  tlc $f "bug (extra): ignore external -> other 7 intact"       fs_bug_baseline_ignore_external "$S $P $T $D $W $E $N" ok
  tlc $f "bug 5: allow empty commit    -> HEAD advances"         fs_bug_allow_empty_commit "$E" violation
  tlc $f "bug 5: allow empty commit    -> other 7 intact"        fs_bug_allow_empty_commit "$S $P $T $D $W $B $N" ok
  tlc $f "bug (extra): partial-kind guard -> import-only rejected" fs_bug_guard_partial_kinds "$N" violation
  tlc $f "bug (extra): partial-kind guard -> other 7 intact"     fs_bug_guard_partial_kinds "$S $P $T $D $W $B $E" ok
  obs $f "reachable: strict sub-slice commit lands"              fs_real "obsSliceSmallerLanded"
  obs $f "reachable: dep_order-only error caught"                fs_real "obsDepOrderErrorCaught"
  obs $f "reachable: >= 2-hop error caught on sub-slice"         fs_real "obsTransitiveErrorCaught"
  obs $f "reachable: setup -> sys.path import round-trips"       fs_real "obsSysPathOrderRoundTrips"
  obs $f "reachable: mod b; mod a; order round-trips"            fs_real "obsModOrderRoundTrips"
  obs $f "reachable: doc-attached fn + import round-trips"       fs_real "obsDocAttachedRoundTrips"
  obs $f "reachable: rename_symbol via tests/ mycrate::sym"      fs_real "obsRenamedViaCrateName"
  obs $f "reachable: rename_symbol via cfg(test) mod x;"         fs_real "obsRenamedViaCfgTestMod"
  obs $f "reachable: partial rename caught in tests/"            fs_real "obsPartialRenameRejected"
  obs $f "reachable: cfg(test) mod x; type error rejected"       fs_real "obsCfgTestModErrorRejected"
  obs $f "reachable: clean file deletion lands"                  fs_real "obsDeleteLanded"
  obs $f "reachable: deleting core.rs under util.rs rejected"    fs_real "obsBrokenDeleteRejected"
  obs $f "reachable: membership served from cache"               fs_real "obsCacheHitServed"
  obs $f "reachable: manifest edit reroutes agent.rs"            fs_real "obsReroutedAfterManifestEdit"
  obs $f "reachable: pre-existing wasm TS2307 suppressed, lands" fs_real "obsPreexistingWasmSuppressed"
  obs $f "reachable: new wasm import rejected"                   fs_real "obsNewWasmImportRejected"
  obs $f "reachable: edited wasm import line rejected"           fs_real "obsEditedImportRejected"
  obs $f "reachable: internal ./gone TS2307 rejected"            fs_real "obsInternalNotFoundRejected"
  obs $f "reachable: pre-existing internal TS2307 rejected"    fs_real "obsInternalPreexistingRejected"
  obs $f "reachable: impacted call error rejected"               fs_real "obsImpactedCallErrorRejected"
  obs $f "reachable: type error rejected"                        fs_real "obsTypeErrorRejected"
  obs $f "reachable: empty tx rejected"                          fs_real "obsEmptyTxRejected"
  obs $f "reachable: import-only tx lands"                       fs_real "obsImportOnlyLanded"
  obs $f "reachable: container-only tx lands"                    fs_real "obsContainerOnlyLanded"
  obs $f "reachable: delete-only tx lands"                       fs_real "obsDeleteOnlyLanded"
  echo
}

check_network_tx() {
  local f=network_tx_server.qnt
  local X="invExpiredTxCannotCommit" P="invLeaseReaperNoDanglingPin" I="invIdempotentRetryExactOnce"
  local C="invParallelPhase1CasSound" F="invFailedCommitPreservesTxAndPin" S="invStagedReadEquivOverlay"
  echo "#### Model 17: networked tx server: lease-backed txs + reaper, idempotent retry, lock-free Phase 1 + Phase 2 CAS, failed-commit survival, staged-read overlay ($f)"
  tlc $f "real: all 6 invariants (exhaustive)"                   ntx_real "invAll" ok
  tlc $f "bug 1a: commit w/o lease check -> expired tx commits"  ntx_bug_commit_expired "$X" violation
  tlc $f "bug 1a: commit w/o lease check -> other 5 intact"      ntx_bug_commit_expired "$P $I $C $F $S" ok
  tlc $f "bug (extra): heartbeat revives -> expired tx commits"  ntx_bug_heartbeat_revives "$X" violation
  tlc $f "bug (extra): heartbeat revives -> other 5 intact"      ntx_bug_heartbeat_revives "$P $I $C $F $S" ok
  tlc $f "bug 1b: reaper keeps pin     -> dangling pin wedges GC" ntx_bug_reap_keeps_pin "$P" violation
  tlc $f "bug 1b: reaper keeps pin     -> other 5 intact"        ntx_bug_reap_keeps_pin "$X $I $C $F $S" ok
  tlc $f "bug 2: skip idempotency key  -> double commit / op"    ntx_bug_skip_idempotency "$I" violation
  tlc $f "bug 2: skip idempotency key  -> other 5 intact"        ntx_bug_skip_idempotency "$X $P $C $F $S" ok
  tlc $f "bug (extra): cache not atomic -> re-exec after crash"  ntx_bug_cache_not_atomic "$I" violation
  tlc $f "bug (extra): cache not atomic -> other 5 intact"       ntx_bug_cache_not_atomic "$X $P $C $F $S" ok
  tlc $f "bug 3: trust Phase-1 verdict -> stale validation lands" ntx_bug_trust_phase1 "$C" violation
  tlc $f "bug 3: trust Phase-1 verdict -> other 5 intact"        ntx_bug_trust_phase1 "$X $P $I $F $S" ok
  tlc $f "bug (extra): CAS w/o deps(impacted) -> unsound land"   ntx_bug_cas_no_impacted_deps "$C" violation
  tlc $f "bug (extra): CAS w/o deps(impacted) -> other 5 intact" ntx_bug_cas_no_impacted_deps "$X $P $I $F $S" ok
  tlc $f "bug 4: drop tx on failed commit -> staged work lost"   ntx_bug_drop_tx_on_fail "$F" violation
  tlc $f "bug 4: drop tx on failed commit -> other 5 intact"     ntx_bug_drop_tx_on_fail "$X $P $I $C $S" ok
  tlc $f "bug (extra): unpin on failed commit -> dangling base"  ntx_bug_unpin_on_fail "$F" violation
  tlc $f "bug (extra): unpin on failed commit -> other 5 intact" ntx_bug_unpin_on_fail "$X $P $I $C $S" ok
  tlc $f "bug 5: staged read uses main -> overlay mismatch"      ntx_bug_staged_reads_main "$S" violation
  tlc $f "bug 5: staged read uses main -> other 5 intact"        ntx_bug_staged_reads_main "$X $P $I $C $F" ok
  tlc $f "bug (extra): leak staged to main -> uncommitted read"  ntx_bug_leak_staged_to_main "$S" violation
  tlc $f "bug (extra): leak staged to main -> other 5 intact"    ntx_bug_leak_staged_to_main "$X $P $I $C $F" ok
  tlc $f "bug (extra): delete wins     -> re-created reads absent" ntx_bug_delete_wins "$S" violation
  tlc $f "bug (extra): delete wins     -> other 5 intact"        ntx_bug_delete_wins "$X $P $I $C $F" ok
  obs $f "reachable: heartbeat-extended tx commits"              ntx_real "obsHeartbeatExtendedCommit"
  obs $f "reachable: crashed VM's tx reaped, base GC'd"          ntx_real "obsCrashedTxReapedAndReclaimed"
  obs $f "reachable: expired tx reaped, pin released"            ntx_real "obsExpiredTxReapedPinReleased"
  obs $f "reachable: write_symbol retry served from cache"       ntx_real "obsRetryWriteServedFromCache"
  obs $f "reachable: commit retry served from cache"             ntx_real "obsRetryCommitServedFromCache"
  obs $f "reachable: retry after server crash from cache"        ntx_real "obsRetryAfterCrashServedFromCache"
  obs $f "reachable: Phase 1 runs while other holds the lock"    ntx_real "obsPhase1WhileLockHeld"
  obs $f "reachable: dependency drift rejected at Phase 2"       ntx_real "obsDepDriftRejected"
  obs $f "reachable: impacted drift rejected at Phase 2"         ntx_real "obsImpactedDriftRejected"
  obs $f "reachable: both workers' commits land"                 ntx_real "obsBothWorkersLanded"
  obs $f "reachable: behind-HEAD tx lands (disjoint drift)"      ntx_real "obsBehindHeadDisjointLanded"
  obs $f "reachable: validation fail -> fix -> retry lands"      ntx_real "obsFixAndRetryLanded"
  obs $f "reachable: stale base -> rebase -> retry lands"        ntx_real "obsRebaseAndRetryLanded"
  obs $f "reachable: abandoned tx's base GC'd after expiry"      ntx_real "obsAbandonedTxBaseReclaimed"
  obs $f "reachable: staged read differs from main read"         ntx_real "obsStagedReadIsolated"
  obs $f "reachable: staged read sees base, not newer main"      ntx_real "obsStagedReadsBaseNotMain"
  obs $f "reachable: write after delete visible in tx"           ntx_real "obsWriteAfterDeleteVisible"
  obs $f "reachable: staged imports visible in read_container"   ntx_real "obsStagedImportsVisible"
  echo
}

check_delta_and_readpool() {
  local f=delta_and_readpool.qnt
  local Q="invDeltaEquivFullProjection" A="invDeltaApplySafeAndAtomic" O="invTxDeltaOwnerOnly"
  local P="invReadPoolSingleSnapshot" L="invReadPoolLockOrderSafe"
  echo "#### Model 18: O(k) VM delta bundles (snapshot/tx equivalence, safe atomic apply, tx-owner ACL) + SQLite WAL ReadPool (single-snapshot reads, lock order) ($f)"
  tlc $f "real: all 5 invariants (exhaustive)"                    dr_real "invAll" ok
  tlc $f "real: delta equivalence + apply safety"                 dr_real "$Q $A" ok
  tlc $f "real: owner ACL + pinned reads + lock order"            dr_real "$O $P $L" ok
  tlc $f "bug 1a: miss deletes       -> stale VM files"          dr_bug_delta_miss_delete "$Q" violation
  tlc $f "bug 1a: miss deletes       -> other 4 intact"          dr_bug_delta_miss_delete "$A $O $P $L" ok
  tlc $f "bug 1b: miss ref container -> stale caller import"     dr_bug_delta_miss_ref_container "$Q" violation
  tlc $f "bug 1b: miss ref container -> other 4 intact"          dr_bug_delta_miss_ref_container "$A $O $P $L" ok
  tlc $f "bug 2a: mutate hard link   -> base image corrupted"    dr_bug_apply_mutate_hardlink "$A" violation
  tlc $f "bug 2a: mutate hard link   -> other 4 intact"          dr_bug_apply_mutate_hardlink "$Q $O $P $L" ok
  tlc $f "bug 2b: no precheck        -> partial on reject"       dr_bug_apply_no_precheck "$A" violation
  tlc $f "bug 2b: no precheck        -> other 4 intact"          dr_bug_apply_no_precheck "$Q $O $P $L" ok
  tlc $f "bug 2c: allow traversal    -> write escapes root"      dr_bug_apply_allow_traversal "$A" violation
  tlc $f "bug 2c: allow traversal    -> other 4 intact"          dr_bug_apply_allow_traversal "$Q $O $P $L" ok
  tlc $f "bug 3: no tx owner check   -> staged delta leaks"      dr_bug_tx_delta_no_owner_check "$O" violation
  tlc $f "bug 3: no tx owner check   -> other 4 intact"          dr_bug_tx_delta_no_owner_check "$Q $A $P $L" ok
  tlc $f "bug 4: no read tx          -> torn read"               dr_bug_readpool_no_read_tx "$P" violation
  tlc $f "bug 4: no read tx          -> other 4 intact"          dr_bug_readpool_no_read_tx "$Q $A $O $L" ok
  tlc $f "bug 5a: backfill holds lease -> lock order / deadlock" dr_bug_backfill_holds_lease "$L" violation
  tlc $f "bug 5a: backfill holds lease -> other 4 intact"        dr_bug_backfill_holds_lease "$Q $A $O $P" ok
  tlc $f "bug 5b: read conn writes   -> read-only violated"      dr_bug_read_conn_writes "$L" violation
  tlc $f "bug 5b: read conn writes   -> other 4 intact"          dr_bug_read_conn_writes "$Q $A $O $P" ok
  obs $f "reachable: O(k) snapshot delta applied"                 dr_real "obsOkSnapshotDeltaApplied"
  obs $f "reachable: path move -> full-diff fallback, equal"      dr_real "obsFullDiffFallbackOnPathMove"
  obs $f "reachable: snapshot delta deletes a file"               dr_real "obsSnapshotDeltaDeletes"
  obs $f "reachable: tx delta re-projects untouched caller"       dr_real "obsTxDeltaCrossContainerRewrite"
  obs $f "reachable: tx delta deletes a file"                     dr_real "obsTxDeltaDeletes"
  obs $f "reachable: hard-linked base untouched after apply"      dr_real "obsHardLinkedBaseUntouched"
  obs $f "reachable: tampered bundle rejected, dir unchanged"     dr_real "obsTamperedBundleRejected"
  obs $f "reachable: retry after I/O failure completes"           dr_real "obsRetryAfterIoErrorOk"
  obs $f "reachable: re-applying a verified bundle is a no-op"    dr_real "obsReapplyIdempotent"
  obs $f "reachable: If-None-Match revalidation -> 304"           dr_real "obsEtag304"
  obs $f "reachable: owner reads its own tx delta"                dr_real "obsOwnerReadsOwnTxDelta"
  obs $f "reachable: admin reads a tx delta"                      dr_real "obsAdminReadsTxDelta"
  obs $f "reachable: non-owner reader gets 403"                   dr_real "obsNonOwnerForbidden"
  obs $f "reachable: pooled read pinned across live commit"       dr_real "obsPinnedAcrossLiveCommit"
  obs $f "reachable: BEGIN DEFERRED pins at first SELECT"         dr_real "obsDeferredPinAtFirstSelect"
  obs $f "reachable: writer-mutex fallback read consistent"       dr_real "obsWriterFallbackConsistent"
  obs $f "reachable: backfill release->rebuild->fallback"         dr_real "obsBackfillReleaseRebuildFallback"
  obs $f "reachable: backfill then index hit"                     dr_real "obsBackfillThenHit"
  obs $f "reachable: concurrent backfill re-check skips rebuild"  dr_real "obsBackfillRecheckSkipsRebuild"
  obs $f "reachable: reader blocks on busy pool slot"             dr_real "obsBlockedOnBusySlot"
  echo
}

check_dynamic_repo_onboard() {
  local f=dynamic_repo_onboard.qnt
  echo "#### Model 20: dynamic repo onboarding (atomic registry.json, live reload, fail-closed import, 409, Admin RBAC) ($f)"
  local X=invRegistryAtomic L=invLiveDiskCoherent U=invOpenReposUndisturbed
  local F=invFailClosed D=invDuplicateRejected A=invAdminOnly
  tlc $f "real: all 6 invariants (exhaustive)"                       onb_real "invAll" ok
  # nonatomic persist / ready-before-persist also orphan open txs (a crash on a torn / stale
  # registry.json drops repos whose txs are durable), so U is not in their "intact" sets.
  tlc $f "bug: in-place registry write -> torn registry.json"       onb_bug_nonatomic_persist "$X" violation
  tlc $f "bug: in-place registry write -> L F D A intact"           onb_bug_nonatomic_persist "$L $F $D $A" ok
  tlc $f "bug: Ready before persist    -> live/disk incoherent"     onb_bug_ready_before_persist "$L" violation
  tlc $f "bug: Ready before persist    -> X F D A intact"           onb_bug_ready_before_persist "$X $F $D $A" ok
  tlc $f "bug: reload rebuilds handles -> open tx orphaned"         onb_bug_reload_rebuilds "$U" violation
  tlc $f "bug: reload rebuilds handles -> other 5 intact"           onb_bug_reload_rebuilds "$X $L $F $D $A" ok
  tlc $f "bug: finalize rebuilds map   -> open tx orphaned"         onb_bug_finalize_rebuilds_all "$U" violation
  tlc $f "bug: finalize rebuilds map   -> other 5 intact"           onb_bug_finalize_rebuilds_all "$X $L $F $D $A" ok
  tlc $f "bug: route Importing repos   -> half-imported exposed"    onb_bug_expose_importing "$F" violation
  tlc $f "bug: route Importing repos   -> other 5 intact"           onb_bug_expose_importing "$X $L $U $D $A" ok
  tlc $f "bug: no rollback on failure  -> half-imported persisted"  onb_bug_fail_open "$F" violation
  tlc $f "bug: no rollback on failure  -> other 5 intact"           onb_bug_fail_open "$X $L $U $D $A" ok
  tlc $f "bug: 409 ignores in-flight   -> duplicate onboarding"     onb_bug_dup_ignores_inflight "$D" violation
  tlc $f "bug: 409 ignores in-flight   -> other 5 intact"           onb_bug_dup_ignores_inflight "$X $L $U $F $A" ok
  tlc $f "bug: skip Admin RBAC         -> non-admin onboards"       onb_bug_skip_rbac "$A" violation
  tlc $f "bug: skip Admin RBAC         -> other 5 intact"           onb_bug_skip_rbac "$X $L $U $F $D" ok
  obs $f "reachable: r1 + r2 import concurrently, r0 tx live"       onb_real "obsConcurrentImportsWhileTxLive"
  obs $f "reachable: onboarded Ready, r0 tx/handle untouched"       onb_real "obsOnboardedWhileTxLive"
  obs $f "reachable: tx on a dynamically onboarded repo"            onb_real "obsTxOnOnboardedRepo"
  obs $f "reachable: failed import rolled back, retry Ready"        onb_real "obsFailedRolledBackThenReady"
  obs $f "reachable: 409 on in-flight duplicate"                    onb_real "obsDuplicateInFlight409"
  obs $f "reachable: 409 on already-open repo_id"                   onb_real "obsDuplicateExisting409"
  obs $f "reachable: 403 for non-Admin token"                       onb_real "obsNonAdmin403"
  obs $f "reachable: live reload keeps open tx attached"            onb_real "obsReloadKeepsOpenTx"
  # Exhaustive (TLC): `crash` fires once, so random walks rarely spend it after an onboarding.
  tlc $f "reachable: crash-restart re-opens onboarded repo"         onb_real "not(obsCrashRecoversOnboarded)" violation
  echo
}

check_text_warm_runner() {
  local f=text_and_warm_runner.qnt
  local W="invLanguageWins" F="invFailClosed" M="invMixedAtomic" L="invTextLossless"
  local SX="invSlotExclusive" DX="invTargetDirExclusive" CC="invNoCrossContamination" RP="invRepoRootPristine"
  echo "#### Model 19: passthrough text containers (routing priority, fail-closed, atomic mixed commits, lossless) + warm per-slot CARGO_TARGET_DIR isolation ($f)"
  tlc $f "real (text=builtin): all 4 text invariants"            twr_text_real "invAll" ok
  tlc $f "real (no text=builtin): all 4 text invariants"         twr_text_real_no_text "invAll" ok
  tlc $f "real: warm runner slots, all 4 runner invariants"      twr_runner_real "invAll" ok
  tlc $f "bug: text shadows language  -> README.md as text"      twr_text_bug_text_shadows_language "$W" violation
  tlc $f "bug: text shadows language  -> other 3 intact"         twr_text_bug_text_shadows_language "$F $M $L" ok
  tlc $f "bug: text fail-open         -> .lean w/o text=builtin" twr_text_bug_text_fail_open "$F" violation
  tlc $f "bug: text fail-open         -> other 3 intact"         twr_text_bug_text_fail_open "$W $M $L" ok
  tlc $f "bug: split text commit      -> half-applied commit"    twr_text_bug_split_text_commit "$M" violation
  tlc $f "bug: split text commit      -> other 3 intact"         twr_text_bug_split_text_commit "$W $F $L" ok
  tlc $f "bug: skip text conflict     -> manifest race lands"    twr_text_bug_skip_text_conflict "$M" violation
  tlc $f "bug: skip text conflict     -> other 3 intact"         twr_text_bug_skip_text_conflict "$W $F $L" ok
  tlc $f "bug: text normalize         -> CRLF bytes lost"        twr_text_bug_text_normalize "$L" violation
  tlc $f "bug: text normalize         -> other 3 intact"         twr_text_bug_text_normalize "$W $F $M" ok
  tlc $f "bug: shared target dir      -> two runs, one dir"      twr_runner_bug_shared_target_dir "$DX" violation
  tlc $f "bug: shared target dir      -> cross-contaminated"     twr_runner_bug_shared_target_dir "$CC" violation
  tlc $f "bug: shared target dir      -> slots + repo intact"    twr_runner_bug_shared_target_dir "$SX $RP" ok
  tlc $f "bug: slot dir in repo_root  -> repo_root written"      twr_runner_bug_slot_dir_in_repo_root "$RP" violation
  tlc $f "bug: slot dir in repo_root  -> other 3 intact"         twr_runner_bug_slot_dir_in_repo_root "$SX $DX $CC" ok
  tlc $f "bug: release slot early     -> slot double-booked"     twr_runner_bug_release_slot_early "$SX" violation
  tlc $f "bug: release slot early     -> two runs, one dir"      twr_runner_bug_release_slot_early "$DX" violation
  tlc $f "bug: release slot early     -> cross-contaminated"     twr_runner_bug_release_slot_early "$CC" violation
  tlc $f "bug: release slot early     -> repo_root intact"       twr_runner_bug_release_slot_early "$RP" ok
  obs $f "reachable: README.md -> markdown despite text=builtin" twr_text_real "obsLanguageWinsOverText"
  obs $f "reachable: .lean lands as a passthrough text ctr"      twr_text_real "obsTextFallbackLanded"
  obs $f "reachable: unconfigured ext rejected (no text)"        twr_text_real_no_text "obsUnconfiguredRejected"
  obs $f "reachable: code + Cargo.toml commit atomically"        twr_text_real "obsMixedCommitAtomic"
  obs $f "reachable: CRLF bytes round-trip verbatim"             twr_text_real "obsCrlfRoundTrip"
  obs $f "reachable: concurrent manifest race caught (Ph. 2)"    twr_text_real "obsManifestRaceCaught"
  obs $f "reachable: code w/o manifest feature rejected"         twr_text_real "obsCodeWithoutManifestRejected"
  obs $f "reachable: same slot reuses warm target dir"           twr_runner_real "obsWarmReuse"
  obs $f "reachable: third run blocks on busy slots"             twr_runner_real "obsBlockedOnBusySlot"
  obs $f "reachable: concurrent runs in isolated slot dirs"      twr_runner_real "obsConcurrentSlotsIsolated"
  echo
}

check_merge_resolutions() {
  local f=merge_resolutions.qnt
  local D="invNoSilentConflictDrop" X="invNoExtraneousOverride" V="invResolvedValid" O="invPreservesOrthogonal"
  echo "#### Model 21: N-way merge with manual conflict resolutions (merge_branches resolutions + target_ref) ($f)"
  tlc $f "real: all 4 invariants (exhaustive)"                      merge_res_real "invAll" ok
  tlc $f "bug: allow extraneous keys  -> non-conflict overwritten"  merge_res_bug_allow_extraneous "$X" violation
  tlc $f "bug: allow extraneous keys  -> orthogonal edit lost"      merge_res_bug_allow_extraneous "$O" violation
  tlc $f "bug: allow extraneous keys  -> D V intact"                merge_res_bug_allow_extraneous "$D $V" ok
  tlc $f "bug: skip resolved validation -> invalid merge lands"     merge_res_bug_skip_validation "$V" violation
  tlc $f "bug: skip resolved validation -> D X O intact"            merge_res_bug_skip_validation "$D $X $O" ok
  tlc $f "bug: drop unresolved conflict -> silent conflict drop"    merge_res_bug_drop_unresolved "$D" violation
  tlc $f "bug: drop unresolved conflict -> X V O intact"            merge_res_bug_drop_unresolved "$X $V $O" ok
  tlc $f "reachable: genuine conflict resolved & committed"         merge_res_real "not(obsResolvedCommitted)" violation
  tlc $f "reachable: resolved merge keeps orthogonal edit"          merge_res_real "not(obsResolvedWithOrthogonal)" violation
  tlc $f "reachable: 3-way resolved merge into a branch ref"        merge_res_real "not(obsThreeWayResolvedIntoBranch)" violation
  tlc $f "reachable: extraneous resolution key rejected"            merge_res_real "not(obsExtraneousRejected)" violation
  tlc $f "reachable: unresolved conflict rejected"                  merge_res_real "not(obsUnresolvedRejected)" violation
  tlc $f "reachable: invalid resolution rejected by validator"      merge_res_real "not(obsInvalidResolutionRejected)" violation
  echo
}

check_git_provenance() {
  local f=git_provenance.qnt
  local A="invNoFalseSelfConflict" H="invFailClosedOnHumanEdit" C="invNoLocalClobber"
  echo "#### Model 22: export -> GitHub squash/rebase merge -> re-import provenance continuity ($f)"
  tlc $f "real: merge keeps inherited receipt provenance" merge_receipt_stamp_real "invInheritedReceipt invNewOutputStamped" ok
  tlc $f "bug: merge restamps inherited receipt provenance" merge_receipt_stamp_bug_restamp_inherited invInheritedReceipt violation
  tlc $f "real: all 3 invariants (exhaustive)"                   git_provenance_real "invAll" ok
  tlc $f "bug: trust unverified receipt -> human edit dropped"  git_provenance_bug_trust_unverified_receipt "$H" violation
  tlc $f "bug: trust unverified receipt -> other 2 intact"      git_provenance_bug_trust_unverified_receipt "$A $C" ok
  tlc $f "bug: direct sync onto main    -> local edit clobbered" git_provenance_bug_direct_sync_clobber "$C" violation
  # direct sync also bypasses the merge, so a reviewer+local edit lands with no SymbolConflict.
  tlc $f "bug: direct sync onto main    -> no conflict reported" git_provenance_bug_direct_sync_clobber "$H" violation
  tlc $f "bug: direct sync onto main    -> no false conflict"   git_provenance_bug_direct_sync_clobber "$A" ok
  obs $f "reachable: unchanged re-import, local v2 wins cleanly" git_provenance_real "obsCleanConvergence"
  obs $f "reachable: reviewer + local edit -> SymbolConflict"   git_provenance_real "obsFailClosedConflict"
  obs $f "reachable: reviewer-only edit adopted on main"        git_provenance_real "obsReviewerEditAdopted"
  echo
}

check_adapter_promotion() {
  local f=adapter_promotion.qnt
  local B="invByteExactPreserved" F="invFailClosedPromotion" R="invRegistryGraphCoherent"
  local C="invConcurrentTxSafe" A="invAdminGated"
  echo "#### Model 23: atomic live adapter promotion (byte-exact gate, fail-closed, journaled crash recovery, MVCC tx safety, admin RBAC) ($f)"
  tlc $f "real: all 5 invariants (exhaustive)"                    pr_real "invAll" ok
  tlc $f "real: byte-exact + fail-closed + coherence"             pr_real "$B $F $R" ok
  tlc $f "real: concurrent tx safety + admin gate"                pr_real "$C $A" ok
  tlc $f "bug 1: skip byte-exact gate  -> bytes change"           pr_bug_skip_byte_check "$B" violation
  tlc $f "bug 1: skip byte-exact gate  -> other 4 intact"         pr_bug_skip_byte_check "$F $R $C $A" ok
  tlc $f "bug 2: registry.json first   -> failure persists"       pr_bug_registry_first "$F" violation
  tlc $f "bug 2: registry.json first   -> other 4 intact"         pr_bug_registry_first "$B $R $C $A" ok
  tlc $f "bug 3: partial on failure    -> main mutated"           pr_bug_partial_on_failure "$F" violation
  tlc $f "bug 3: partial on failure    -> other 4 intact"         pr_bug_partial_on_failure "$B $R $C $A" ok
  tlc $f "bug 4: no write-ahead journal -> split brain on crash"  pr_bug_no_journal "$R" violation
  tlc $f "bug 4: no write-ahead journal -> other 4 intact"        pr_bug_no_journal "$B $F $C $A" ok
  tlc $f "bug 5: no hot swap           -> live != registry"       pr_bug_no_hot_swap "$R" violation
  tlc $f "bug 5: no hot swap           -> other 4 intact"         pr_bug_no_hot_swap "$B $F $C $A" ok
  tlc $f "bug 6: no sym_ver bump       -> stale tx overwrites"    pr_bug_no_symver_bump "$C" violation
  tlc $f "bug 6: no sym_ver bump       -> other 4 intact"         pr_bug_no_symver_bump "$B $F $R $A" ok
  tlc $f "bug 7: bump every container  -> unrelated tx broken"    pr_bug_bump_all_containers "$C" violation
  tlc $f "bug 7: bump every container  -> other 4 intact"         pr_bug_bump_all_containers "$B $F $R $A" ok
  tlc $f "bug 8: repo admin adds stdio -> RBAC bypass"            pr_bug_repo_admin_stdio "$A" violation
  tlc $f "bug 8: repo admin adds stdio -> other 4 intact"         pr_bug_repo_admin_stdio "$B $F $R $C" ok
  obs $f "reachable: promoted + hot-swapped live"                 pr_real "obsPromotedAndSwapped"
  obs $f "reachable: byte-exact gate rejects (422)"               pr_real "obsByteGateRejected"
  obs $f "reachable: spawn failure rejects (422)"                 pr_real "obsSpawnRejected"
  obs $f "reachable: RBAC rejects (401/403)"                      pr_real "obsRbacRejected"
  obs $f "reachable: candidate changed -> conflict, no write"     pr_real "obsConflictAborted"
  obs $f "reachable: stale tx on promoted ctr -> conflict"        pr_real "obsStaleTxConflict"
  obs $f "reachable: unrelated tx lands after promotion"          pr_real "obsUnrelatedTxLanded"
  obs $f "reachable: crash after commit -> rolled forward"        pr_real "obsRolledForward"
  obs $f "reachable: crash before commit -> journal discarded"    pr_real "obsDiscarded"
  echo
}

check_offlock_tx_staging() {
  local f=offlock_tx_staging.qnt
  local L="invNoLostStagedWrites" X="invNoMutatingAndCommitting" Z="invAbortedNeverResurrects"
  local I="invCrossTxIndependence" P="invPreviewPurity"
  echo "#### Model 24: off-lock tx staging & preview (brief-lock halves, per-tx Mutating/Committing guard, abort/reap mid-stage, cross-tx progress, pure preview) ($f)"
  tlc $f "real (3 txs): all 5 invariants (exhaustive)"            offlock_tx_staging_real "invAll" ok
  sim $f "sim (4 txs x 3 writes, stress test)"                    offlock_tx_staging_sim  "invAll" 10000 30 ok
  tlc $f "bug 1: no Mutating guard     -> staged write lost"      offlock_tx_bug_no_mutating_guard "$L" violation
  tlc $f "bug 1: no Mutating guard     -> Mutating+Committing"    offlock_tx_bug_no_mutating_guard "$X" violation
  tlc $f "bug 1: no Mutating guard     -> other 3 intact"         offlock_tx_bug_no_mutating_guard "$Z $I $P" ok
  tlc $f "bug 2: no re-check on finish -> aborted tx resurrected" offlock_tx_bug_resurrect_after_abort "$Z" violation
  tlc $f "bug 2: no re-check on finish -> other 4 intact"         offlock_tx_bug_resurrect_after_abort "$L $X $I $P" ok
  tlc $f "bug 3: lock held off-lock    -> other txs blocked"      offlock_tx_bug_hold_lock_offlock "$I" violation
  tlc $f "bug 3: lock held off-lock    -> other 4 intact"         offlock_tx_bug_hold_lock_offlock "$L $X $Z $P" ok
  tlc $f "bug 4: preview write-back    -> preview not pure"       offlock_tx_bug_preview_writeback "$P" violation
  tlc $f "bug 4: preview write-back    -> staged write lost"      offlock_tx_bug_preview_writeback "$L" violation
  tlc $f "bug 4: preview write-back    -> other 3 intact"         offlock_tx_bug_preview_writeback "$X $Z $I" ok
  obs $f "reachable: commit lands while another tx is Mutating"   offlock_tx_staging_real "obsCommitWhileOtherMutating"
  obs $f "reachable: preview starts while another tx is Mutating" offlock_tx_staging_real "obsPreviewWhileOtherMutating"
  obs $f "reachable: abort/reap during own off-lock stage"        offlock_tx_staging_real "obsAbortDuringOffLockStage"
  obs $f "reachable: late finish_stage rejected (no write/ack)"   offlock_tx_staging_real "obsLateStageRejected"
  obs $f "reachable: same-tx collision refused with TxBusy"       offlock_tx_staging_real "obsTxBusy"
  obs $f "reachable: failed commit -> tx survives with writes"    offlock_tx_staging_real "obsCommitFailedSurvives"
  echo
}

check_durable_tx_restart() {
  local f=durable_tx_restart.qnt
  echo "#### Model 25: crash-durable monotonic tx_id, (agent, session) ownership & stateless HMAC sessions ($f)"
  tlc $f "real: all 5 invariants (exhaustive)"                    dtr_real "invAll" ok
  tlc $f "bug 1: RAM tx_id counter    -> tx_id reused on crash"   dtr_bug_ram_counter_reset     "invNoTxIdReuse"            violation
  tlc $f "bug 1: RAM tx_id counter    -> cross-session aliasing"  dtr_bug_ram_counter_reset     "invNoCrossSessionAliasing" violation
  tlc $f "bug 2: agent-only ownership -> cross-session aliasing"  dtr_bug_agent_only_ownership  "invNoCrossSessionAliasing" violation
  tlc $f "bug 3: drop staged on crash -> acked stage lost"        dtr_bug_drop_staged_on_crash  "invAckedStageDurable"      violation
  tlc $f "bug 4: RAM session table    -> session lost on restart" dtr_bug_ram_session_table     "invSessionSurvivesRestart" violation
  tlc $f "bug 5: RAM idem log         -> duplicate commit"        dtr_bug_idem_log_in_ram       "invIdempotentCommit"       violation
  obs $f "reachable: staged op survives crash and commits"        dtr_real "obsStageSurvivesCrashAndCommits"
  obs $f "reachable: cross-session access on same token refused"  dtr_real "obsCrossSessionSameTokenRefused"
  obs $f "reachable: commit retry after crash is idempotent"      dtr_real "obsRetryAfterCrashIdempotent"
  obs $f "reachable: begin_tx after restart gets fresh id"        dtr_real "obsBeginAfterRestart"
  echo
}

check_remote_worker_pool() {
  local f=remote_worker_pool.qnt
  echo "#### Model 26: supervised sidecars & remote compiler/test worker pool ($f)"
  tlc $f "real: fail-closed, isolated, no wedge, stale gen rej"   rwp_real         "invAll" ok
  tlc $f "real: retries exhausted -> fail closed (Error)"         rwp_real_exhaust "invAll" ok
  tlc $f "bug 1: no respawn           -> permanent Broken pipe"   rwp_bug_no_respawn         "invNoPermanentWedge"             violation
  tlc $f "bug 2: EOF read as Pass     -> fail-open validation"    rwp_bug_fail_open_on_crash "invFailClosedValidation"         violation
  tlc $f "bug 3: accept stale gen     -> fail-open validation"    rwp_bug_accept_stale_gen   "invFailClosedValidation"         violation
  tlc $f "bug 3: accept stale gen     -> stale gen accepted"      rwp_bug_accept_stale_gen   "invStaleGenRejected"             violation
  tlc $f "bug 4: dirty scratch        -> cross-snapshot bytes"    rwp_bug_dirty_scratch      "invNoCrossSnapshotContamination" violation
  obs $f "reachable: crash -> respawn -> valid job passes"        rwp_real "obsCrashThenRespawnThenPass"
  obs $f "reachable: invalid job fails closed after crash"        rwp_real "obsInvalidFailsClosedAfterCrash"
  obs $f "reachable: stale-generation reply ignored"              rwp_real "obsStaleReplyIgnored"
  echo
}

check_server_scheduler_lanes() {
  local f=server_scheduler_lanes.qnt
  echo "#### Model 27: 3-lane scheduler & weighted MemoryBudget admission control ($f)"
  tlc $f "real: bounded RAM, exclusive slots, no HOL, clean idle" ssl_real "invAll" ok
  tlc $f "bug 1: count-only test cap  -> RAM budget exceeded"     ssl_bug_unbounded_test_ram    "invMemBounded"        violation
  tlc $f "bug 2: leak permit on cancel -> leaked weight"          ssl_bug_leak_permit_on_cancel "invMemBounded"        violation
  tlc $f "bug 2: leak permit on cancel -> dirty idle state"       ssl_bug_leak_permit_on_cancel "invCleanIdle"         violation
  tlc $f "bug 3: no slot check        -> shared worker slot"      ssl_bug_shared_slot           "invSlotExclusive"     violation
  tlc $f "bug 4: fast lane needs slot -> head-of-line block"      ssl_bug_shared_pool_hol       "invNoFastHolBlocking" violation
  obs $f "reachable: fast AST admitted while RAM+slots full"      ssl_real "obsFastDuringFullMem"
  obs $f "reachable: overloaded test rejected with 429"           ssl_real "obsReject429"
  obs $f "reachable: cancel + timeout recover cleanly"            ssl_real "obsRecoverAfterCancelTimeout"
  obs $f "reachable: all compiler slots run in parallel"          ssl_real "obsAllSlotsUsedInParallel"
  echo
}

check_group_commit_bisect() {
  local f=group_commit_bisect.qnt
  echo "#### Model 28: pre-commit bisecting group commit ($f)"
  tlc $f "real: sound, no reverts, no lost updates, good kept"    gcb_real "invAll" ok
  tlc $f "bug 1: commit before check  -> invalid tx on main"      gcb_bug_commit_before_validate         "invNeverCommitsInvalid"     violation
  tlc $f "bug 1: commit before check  -> main reverted"           gcb_bug_commit_before_validate         "invNoReverts"               violation
  tlc $f "bug 2: reject whole batch   -> valid peer dropped"      gcb_bug_reject_whole_batch             "invValidNotDroppedByBadPeer" violation
  tlc $f "bug 3: skip right recheck   -> pairwise conflict lands" gcb_bug_skip_recheck_after_left_commit "invNeverCommitsInvalid"     violation
  tlc $f "reachable (TLC): multi-tx batch lands in 1 pass"        gcb_real "notObsBatchLandedMulti"               violation
  tlc $f "reachable (TLC): bisect isolates bad & lands good"      gcb_real "notObsBisectIsolatedBadAndLandedGood" violation
  tlc $f "reachable (TLC): pairwise conflict isolated on split"   gcb_real "notObsPairwiseConflictIsolated"       violation
  tlc $f "reachable (TLC): stale tx rebased & landed"             gcb_real "notObsStaleRebasedLanded"             violation
  echo
}

check_rebase_tx_rank_shift() {
  local f=rebase_tx_rank_shift.qnt
  echo "#### Model 29: rebase_tx mid-container rank-shift & body conflict safety ($f)"
  tlc $f "real: shifted bodies fresh, conflicts fail closed, ranks ok" rtr_real "invAll" ok
  tlc $f "bug 1: keep stale shifted body -> HEAD body reverted"         rtr_bug_keep_stale_shifted_body   "invNoStaleBodyOnRankShift" violation
  tlc $f "bug 2: silent drop conflict    -> HEAD overwritten"          rtr_bug_silent_drop_body_conflict "invBodyConflictFailClosed" violation
  obs $f "reachable: mid-insert rebased over sibling edit"             rtr_real "obsMidInsertRebasedOverSiblingEdit"
  obs $f "reachable: concurrent same-body edit conflicted"             rtr_real "obsConcurrentBodyEditConflicted"
  echo
}

check_adapter_residency() {
  local f=adapter_residency.qnt
  if [ ! -f "$f" ]; then
    if [ "$which" = all ]; then
      echo "SKIP  adapter residency model (missing $f)"
    else
      echo "Missing Quint source: models/$f" >&2
      failed=1
    fi
    return
  fi
  echo "#### Model 30: lazy adapter residency and single-flight repository open ($f)"
  tlc "$f" "real: cap, safe borrow, waiter release, PID ownership" adapter_residency_real \
    "SlotCapRespected NoUseAfterReap SingleFlightNoDeadlock NoZombieLeak" ok
  tlc "$f" "real: fair open and retirement complete" adapter_residency_real \
    "ResidencyProgress" ok temporal
  tlc "$f" "bug: idle reap retires a borrowed slot" adapter_residency_bug_reap_busy \
    "NoUseAfterReap" violation
  echo
}

check_traces() {
  (
    set -e
    local scratch model steps
    local -a quint_cmd
    if [ -x node_modules/.bin/quint ]; then
      quint_cmd=(node_modules/.bin/quint)
    else
      quint_cmd=(quint)
    fi
    scratch=$(mktemp -d)
    trap 'rm -rf "$scratch"' EXIT
    for model in commit merge; do
      steps=8
      if [ "$model" = commit ]; then steps=15; fi
      "${quint_cmd[@]}" run "$model.qnt" --main "${model}Conformance" \
        --init traceInit --step traceNext --backend typescript --seed 1 --max-steps "$steps" \
        --out-itf="$scratch/$model.json" --verbosity 1
    done
    python3 - "$scratch" <<'PY'
import json
from pathlib import Path
import sys

scratch = Path(sys.argv[1])
for model, count in (("commit", 16), ("merge", 9)):
    trace = json.loads((scratch / (model + ".json")).read_text(encoding="utf-8"))
    states = trace["states"]
    if trace["#meta"]["format"] != "ITF" or len(states) != count:
        raise SystemExit(f"{model}: expected {count} ITF states; got {len(states)}")
    for key in ("timestamp", "description"):
        trace["#meta"].pop(key, None)

    def compact(value):
        return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))

    lines = [
        "{",
        '  "#meta": ' + compact(trace["#meta"]) + ",",
        '  "vars": ' + compact(sorted(trace["vars"])) + ",",
        '  "states": [',
    ]
    for index, state in enumerate(states):
        lines.append("    {")
        fields = [f"      {compact(k)}: {compact(v)}" for k, v in sorted(state.items())]
        lines.append(",\n".join(fields))
        lines.append("    }," if index + 1 < len(states) else "    }")
    lines.extend(["  ]", "}", ""])
    (scratch / (model + "_conformance.itf.json")).write_bytes("\n".join(lines).encode("utf-8"))
PY
    mkdir -p traces
    for model in commit merge; do
      cp "$scratch/${model}_conformance.itf.json" traces/
    done
    cd ..
    cargo test -p sace-sim --test it quint_conformance
  )
}

# Unscripted conformance (#213): fresh random `commitConformance` schedules (`fuzzNext`, any
# interleaving of begin/stage, check, commit, rebase_tx and abort by two agents) generated by
# `quint run` across ITF_SEEDS seeds x ITF_STEPS steps, then replayed step-for-step against the
# real Rust `CommitEngine` (`replay_fresh_quint_traces`). Nothing is checked in; the static
# fixtures stay the fast deterministic `cargo test` path.
check_itf() {
  local seeds="${ITF_SEEDS:-24}" steps="${ITF_STEPS:-30}"
  local log="$PWD/logs/itf-commit-fresh.log"
  local t0=$(date +%s)
  local got="ok" scratch seed i base
  local -a quint_cmd=(quint)
  if [ -x node_modules/.bin/quint ]; then quint_cmd=(node_modules/.bin/quint); fi
  scratch=$(mktemp -d)
  base=$(( $(date +%s) % 100000 ))
  : >"$log"
  for i in $(seq 1 "$seeds"); do
    seed=$((base * 1000 + i))
    "${quint_cmd[@]}" run commit.qnt --main commitConformance --init traceInit --step fuzzNext \
      --backend typescript --seed "$seed" --max-samples 1 --max-steps "$steps" \
      --out-itf="$scratch/fresh_${seed}.itf.json" --verbosity 1 >>"$log" 2>&1 || got="error"
  done
  if [ "$got" = ok ]; then
    (cd .. && SACE_QUINT_ITF_DIR="$scratch" cargo test -p sace-sim --test it \
      quint_conformance::replay_fresh_quint_traces -- --exact --nocapture) >>"$log" 2>&1 || got="violation"
    grep -q '^replayed [0-9]* fresh Quint traces' "$log" || got="error"
  fi
  rm -rf "$scratch"
  local t1=$(date +%s)
  local mark="PASS"
  if [ "$got" != "ok" ]; then mark="FAIL"; failed=1; fi
  echo "#### Fresh Quint ITF commit conformance (commit.qnt commitConformance/fuzzNext -> Rust)"
  printf '%-4s  %-52s %-9s %9s traces  %3ds\n' "$mark" "fresh: ${steps}-step random schedules replay in Rust" "$got" "$seeds" "$((t1 - t0))"
  echo
}

check_policy_gate() {
  local f=policy_gate.qnt
  echo "#### Model 31: repository policy at commit, after rebase and on merge_branches ($f)"
  tlc "$f" "real: published changes satisfy all policy rules" policy_gate_real "NoPolicyViolationCommitted DenyPrecedence ProtectedRequiresPrivilege" ok
  tlc "$f" "bug: trusting stale approval violates policy" policy_gate_bug "NoPolicyViolationCommitted" violation
  obs "$f" "reachable: a valid rebased transaction lands" policy_gate_real "obsRebasedCommit"
  tlc "$f" "bug: merge_branches skips policy -> violation lands" policy_gate_merge_bug "NoPolicyViolationCommitted" violation
  tlc "$f" "bug: merge_branches skips policy -> denied path lands" policy_gate_merge_bug "DenyPrecedence" violation
  obs "$f" "reachable: a policy-checked merge lands" policy_gate_real "obsMergeLanded"
  obs "$f" "reachable: admin with protected grant deletes a test" policy_gate_real "obsAdminDeletedTest"
  echo
}

check_sgp_pipeline() {
  local f=sgp_pipeline.qnt
  echo "#### Model 32: SGP pipeline isolation, cleanup, bounded rebase, file routing, write ACL and session handles ($f)"
  tlc $f "real: all six SGP pipeline invariants (exhaustive)" sgp_real "allInvariants" ok
  tlc $f "bug: skip implicit error abort -> leaked tx" sgp_bug_leak_on_error "NoLeakedImplicitTx" violation
  tlc $f "bug: ambiguous edit route stages every match" sgp_bug_ambiguous_route "AutoRoutedEditSingleSymbolIsolation" violation
  tlc $f "bug: overwrite stages unchanged symbols" sgp_bug_stage_unchanged "WriteFileAclAndMvcc" violation
  tlc $f "bug: write_file skips the path ACL" sgp_bug_skip_path_acl "WriteFileAclAndMvcc" violation
  tlc $f "bug: merge skips the engine check" sgp_bug_skip_merge_auth "NoAuthOrOwnershipBypass" violation
  tlc $f "reachable: conflict on a staged symbol" sgp_real "not(obsConflict)" violation
  tlc $f "reachable: retry budget exhausted after peer commits" sgp_real "not(obsRetryExhausted)" violation
  tlc $f "reachable: sibling file edits both land" sgp_real "not(obsSiblingFileEditsLand)" violation
  tlc $f "reachable: a committed branch is merged" sgp_real "not(obsMerged)" violation
  tlc $f "real: session handle isolation and no aliasing" sgp_session_real "allSessionInvariants" ok
  tlc $f "bug: evicted index reused for a new symbol" sgp_bug_reuse_evicted_index "MonotonicNoAliasAfterEviction" violation
  tlc $f "bug: handles shared across sessions of an agent" sgp_bug_share_handles_across_sessions "SessionHandleIsolation" violation
  tlc $f "reachable: eviction then a fresh index" sgp_session_real "not(obsEvictedThenReissued)" violation
  echo
}



check_warm_sandbox_pool() {
  local f=warm_sandbox_pool.qnt
  echo "#### Model 33: shared warm sandbox pool, dynamic slot cap, eviction and delta-reset isolation ($f)"
  tlc "$f" "real: cap, no evict in flight, exclusion, clean reset" warm_sandbox_pool_real "invAll" ok
  tlc "$f" "bug: untracked artifact survives warm reset" warm_sandbox_pool_bug_keep_untracked "invCleanResetBeforeRun" violation
  tlc "$f" "bug: cap check ignores in-flight creations" warm_sandbox_pool_bug_open_without_cap_check "invSlotCapRespected" violation
  tlc "$f" "bug: idle eviction closes a leased slot" warm_sandbox_pool_bug_evict_in_flight "invNoEvictInFlight" violation
  tlc "$f" "reachable: concurrent Cargo and non-Cargo runs" warm_sandbox_pool_real "not(obsConcurrentKinds)" violation
  tlc "$f" "reachable: abort returns a dirty slot with an artifact" warm_sandbox_pool_real "not(obsAbortReturnsDirtyFiles)" violation
  tlc "$f" "reachable: open slots reach the cap" warm_sandbox_pool_real "not(obsCapReached)" violation
  tlc "$f" "reachable: idle eviction then reopen" warm_sandbox_pool_real "not(obsEvictThenReopen)" violation
  echo
}

check_test_gate() {
  local f=test_gate.qnt
  echo "#### Model 36: fail-closed transactional test gate ($f)"
  tlc "$f" "real: all three test gate invariants" test_gate_real "invAll" ok
  tlc "$f" "bug: commit auto-rebases past the tested snapshot" test_gate_bug_ignores_head "invGatedCommitIsTested" violation
  tlc "$f" "bug: in-memory gate lost on restart" test_gate_bug_memory_gate "invGatedCommitIsTested" violation
  tlc "$f" "bug: abort leaves the gate row behind" test_gate_bug_abort_keeps_gate "invClosedTxHasNoGate" violation
  tlc "$f" "reachable: a queued, passing test commits" test_gate_real "not(obsGatedCommit)" violation
  tlc "$f" "reachable: restart keeps an open tx gated" test_gate_real "not(obsRestartKeepsGate)" violation
  tlc "$f" "reachable: head moves after a passing test" test_gate_real "not(obsPassThenHeadMoved)" violation
  echo
}

check_blob_gc() {
  local f=blob_gc.qnt
  echo "#### Model 37: safe GC of content-addressed upload blobs ($f)"
  tlc "$f" "real: no dangling reference, sweep only unreferenced" blob_gc_real "invAll" ok
  tlc "$f" "bug: sweep ignores upload leases -> dangling ref" blob_gc_bug_ignores_leases "noDanglingReference" violation
  tlc "$f" "bug: no grace period -> remote put swept" blob_gc_bug_no_grace "noDanglingReference" violation
  tlc "$f" "reachable: an unreferenced blob is collected" blob_gc_real "not(obsCollected)" violation
  tlc "$f" "reachable: collected content re-uploaded and referenced" blob_gc_real "not(obsRecollectedThenReferenced)" violation
  tlc "$f" "reachable: dedup hit on a referenced blob" blob_gc_real "not(obsDedupHit)" violation
  echo
}

check_pinned_indexes() {
  local f=pinned_indexes.qnt
  echo "#### Model 38: pinned-base SQLite HEAD index lifecycle & overlay reuse ($f) (#284)"
  tlc "$f" "real: all 7 invariants (exhaustive)"                     pinned_indexes_real "invAll" ok
  tlc "$f" "bug: no pin overlay       -> pinned base unindexed"      pinned_indexes_bug_no_pin_overlay "pinnedIndexed" violation
  tlc "$f" "bug: no pin overlay       -> reads still exact"          pinned_indexes_bug_no_pin_overlay "readsExact overlayBaseLive noOrphanIndex" ok
  tlc "$f" "bug: pin overlay after delta -> stale pinned reads"      pinned_indexes_bug_pin_overlay_after_delta "readsExact" violation
  tlc "$f" "bug: own pin counts       -> throwaway overlay"          pinned_indexes_bug_own_pin_counts "noThrowawayOverlay" violation
  tlc "$f" "bug: own pin counts       -> reads still exact"          pinned_indexes_bug_own_pin_counts "readsExact pinnedIndexed" ok
  tlc "$f" "bug: release before CAS   -> failed commit loses pin"    pinned_indexes_bug_release_before_cas "failedCommitKeepsPin" violation
  tlc "$f" "bug: prune ignores pins   -> pinned base unindexed"      pinned_indexes_bug_prune_ignores_pins "pinnedIndexed" violation
  tlc "$f" "bug: no prune on unpin    -> orphan pin overlay"         pinned_indexes_bug_no_prune_on_unpin "noOrphanIndex" violation
  tlc "$f" "reachable: two pins share ONE overlay"                   pinned_indexes_real "not(obsSharedPinOverlay)" violation
  tlc "$f" "reachable: pinned base indexed after 2 main commits"     pinned_indexes_real "not(obsPinnedBaseIndexedAfterTwoCommits)" violation
  tlc "$f" "reachable: oversized pin-only overlay dropped"           pinned_indexes_real "not(obsBudgetDrop)" violation
  tlc "$f" "reachable: 3 sequential commits, no overlay"             pinned_indexes_real "not(obsSequentialNoOverlay)" violation
  echo
}

check_scratch_gc() {
  local f=scratch_gc.qnt
  echo "#### Model 34: dead-PID & stale scratch / cargo-target GC ($f) (#231)"
  tlc $f "real: all five scratch GC invariants (exhaustive)" scratch_gc_real \
    "invLivePidNeverDeleted invActiveScratchPreserved invSizeCapPreservesLive invShutdownOnlyDeletesSelf invDeadTargetsReclaimable" ok
  tlc $f "bug: Unknown treated as Dead -> live PID dir deleted" scratch_gc_bug "invLivePidNeverDeleted" violation
  tlc $f "bug: size cap skips liveness -> live target evicted" scratch_gc_bug_evict_live "invSizeCapPreservesLive" violation
  tlc $f "bug: TTL ignores lease -> in-flight scratch removed" scratch_gc_bug_ttl_only "invActiveScratchPreserved" violation
  tlc $f "bug: lease leaks on crash -> dead target stuck" scratch_gc_bug_lease_leak "invDeadTargetsReclaimable" violation
  tlc $f "bug: shutdown prefix match -> -p12 removed by p1" scratch_gc_bug_shutdown_prefix "invShutdownOnlyDeletesSelf" violation
  tlc $f "reachable: startup sweep reclaims a dead target" scratch_gc_real "not(obsStartupSweepReclaimsDeadTarget)" violation
  tlc $f "reachable: periodic sweep reclaims stale scratch" scratch_gc_real "not(obsPeriodicSweepReclaimsStaleScratch)" violation
  tlc $f "reachable: size-cap LRU evicts a dead target" scratch_gc_real "not(obsSizeCapEvicts)" violation
  tlc $f "reachable: shutdown removes its own -p<self> dirs" scratch_gc_real "not(obsShutdownCleansSelf)" violation
  tlc $f "reachable: restarted PID sweeps another dead PID" scratch_gc_real "not(obsRestartSweepsOtherPid)" violation
  echo
}

check_git_export_safety() {
  local f=git_export_safety.qnt
  local R="invReceiptRequiresLandedExport" O="invOwnerIsolatedForcePush" L="invOffLockNoLostCommits"
  local W="invWorktreeAdvanceScoped" N="invNetworkOffLock"
  echo "#### Model 35: Git bridge export safety: receipt ordering, owner-guarded branches, off-lock network Git (#219) ($f)"
  tlc $f "real: all 6 invariants (exhaustive)"                     git_export_safety_real "invAll" ok
  tlc $f "bug: torn tracking cursor -> ref and cursor differ"     git_export_safety_bug_torn_cursor "invTrackingCursorAtomic" violation
  tlc $f "bug: receipt before push      -> unlanded receipt"       git_export_safety_bug_receipt_before_push "$R" violation
  tlc $f "bug: receipt before push      -> other 4 intact"         git_export_safety_bug_receipt_before_push "$O $L $W $N" ok
  tlc $f "bug: shared owner marker      -> peer branch clobbered"  git_export_safety_bug_shared_owner_marker "$O" violation
  tlc $f "bug: shared owner marker      -> other 4 intact"         git_export_safety_bug_shared_owner_marker "$R $L $W $N" ok
  tlc $f "bug: drop force-with-lease    -> human commit clobbered" git_export_safety_bug_drop_lease "$O" violation
  tlc $f "bug: drop force-with-lease    -> other 4 intact"         git_export_safety_bug_drop_lease "$R $L $W $N" ok
  tlc $f "bug: stale snapshot writeback -> lost commit / cursor"   git_export_safety_bug_stale_snapshot_writeback "$L" violation
  tlc $f "bug: stale snapshot writeback -> other 4 intact"         git_export_safety_bug_stale_snapshot_writeback "$R $O $W $N" ok
  tlc $f "bug: advance any checkout     -> non-target moved"       git_export_safety_bug_advance_any_checkout "$W" violation
  tlc $f "bug: advance any checkout     -> other 4 intact"         git_export_safety_bug_advance_any_checkout "$R $O $L $N" ok
  tlc $f "reachable: agent commit lands during off-lock export"    git_export_safety_real "not(obsCommitDuringExport)" violation
  tlc $f "reachable: push landed, client timeout, no receipt"      git_export_safety_real "not(obsTimeoutLandedNoReceipt)" violation
  tlc $f "reachable: human push mid-flight, lease rejects"         git_export_safety_real "not(obsLeaseRejectedHuman)" violation
  tlc $f "reachable: peer-owned branch refused by marker"          git_export_safety_real "not(obsPeerBranchRefused)" violation
  tlc $f "reachable: human-tipped branch refused by marker"        git_export_safety_real "not(obsHumanBranchRefused)" violation
  tlc $f "reachable: auto_sync overtakes export, no regression"    git_export_safety_real "not(obsSyncOvertookExport)" violation
  tlc $f "reachable: target checkout fast-forwarded"               git_export_safety_real "not(obsWorktreeAdvanced)" violation
  tlc $f "reachable: receipt recorded for landed export"           git_export_safety_real "not(obsReceiptRecorded)" violation
  echo
}

case "$which" in
  traces)    check_traces; failed=$? ;;
  itf)       check_itf ;;
  gc)        check_gc ;;
  merge)     check_merge ;;
  commit)    check_commit ;;
  warnings)  check_warnings ;;
  memory)    check_memory ;;
  sync)      check_sync ;;
  delta)     check_delta ;;
  slice)     check_slice ;;
  extract)   check_extract ;;
  dag)       check_dag ;;
  rust)      check_rust_validator ;;
  authoring) check_authoring ;;
  polyglot)  check_polyglot ;;
  scale)     check_scale_discovery ;;
  rscale)    check_rust_scale ;;
  fidelity)  check_fidelity_slice ;;
  ntx)       check_network_tx ;;
  dpool)     check_delta_and_readpool ;;
  twr)       check_text_warm_runner ;;
  onboard)   check_dynamic_repo_onboard ;;
  merge_res) check_merge_resolutions ;;
  git_provenance) check_git_provenance ;;
  promote)   check_adapter_promotion ;;
  offlock_tx_staging) check_offlock_tx_staging ;;
  durable_tx_restart) check_durable_tx_restart ;;
  remote_worker_pool) check_remote_worker_pool ;;
  server_scheduler_lanes) check_server_scheduler_lanes ;;
  group_commit_bisect) check_group_commit_bisect ;;
  rebase_tx_rank_shift) check_rebase_tx_rank_shift ;;
  adapter_residency) check_adapter_residency ;;
  policy_gate) check_policy_gate ;;
  sgp_pipeline) check_sgp_pipeline ;;
  warm_sandbox_pool) check_warm_sandbox_pool ;;
  scratch_gc) check_scratch_gc ;;
  test_gate) check_test_gate ;;
  blob_gc)   check_blob_gc ;;
  pinned_indexes) check_pinned_indexes ;;
  git_export_safety) check_git_export_safety ;;
  all)       check_gc; check_memory; check_sync; check_delta; check_slice; check_extract; check_dag; check_rust_validator; check_authoring; check_polyglot; check_scale_discovery; check_rust_scale; check_fidelity_slice; check_network_tx; check_delta_and_readpool; check_text_warm_runner; check_dynamic_repo_onboard; check_merge_resolutions; check_git_provenance; check_adapter_promotion; check_offlock_tx_staging; check_durable_tx_restart; check_remote_worker_pool; check_server_scheduler_lanes; check_group_commit_bisect; check_rebase_tx_rank_shift; check_adapter_residency; check_policy_gate; check_sgp_pipeline; check_warm_sandbox_pool; check_scratch_gc; check_blob_gc; check_pinned_indexes; check_test_gate; check_git_export_safety; check_merge; check_commit; check_warnings; check_itf ;;
  *) echo "unknown model: $which (use gc, memory, sync, delta, slice, extract, dag, rust, authoring, polyglot, scale, rscale, fidelity, ntx, dpool, twr, onboard, merge_res, git_provenance, promote, offlock_tx_staging, durable_tx_restart, remote_worker_pool, server_scheduler_lanes, group_commit_bisect, rebase_tx_rank_shift, adapter_residency, policy_gate, sgp_pipeline, warm_sandbox_pool, scratch_gc, blob_gc, pinned_indexes, test_gate, git_export_safety, merge, commit, warnings, traces, itf or all)"; exit 2 ;;
esac

end_all=$(date +%s)
echo "Total elapsed: $((end_all - start_all))s"
if [ "$failed" -eq 0 ]; then echo "ALL CHECKS PASSED"; else echo "SOME CHECKS FAILED (see logs/)"; fi
exit "$failed"
