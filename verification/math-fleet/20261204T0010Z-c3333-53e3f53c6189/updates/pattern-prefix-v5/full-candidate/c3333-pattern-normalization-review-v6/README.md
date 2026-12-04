# Pattern V6: symbolic lookup proof preparation

**Uncompiled candidate.** The full 26-theorem module and full 191-report bridge remain unaccepted. This isolated packet changes only the body of `transposeRaw_parity`; every other source byte is copied exactly from frozen V5. The inherited V5 module comment is historical, and this README records the current V6 status.

## Actual diagnostic

Run 47287306446, job 144886987132, at commit `0dea63e172ab4f85897b0bc35847ee1f88653099` reported a deterministic `whnf` timeout at the 20,000,000-heartbeat limit over theorem 5 (`transposeRaw_parity`, old lines 823–836). The three later unknown-constant errors depend on that missing theorem. The module ultimately stopped at its unchanged 900-second cap after 900.351152729 seconds; every recorded memory-event counter stayed zero. The other eleven dependencies passed 165 reports. The exact raw receipt is retained in `reference/failed-full-v7-receipt.json`; this is declaration-level evidence, not a trace of the particular elaboration step that consumed resources.

The preceding candidate prefix J actually passed four reports in run 47284851292. That accepts the unchanged parity certificate in its diagnostic namespace, not theorem 5 or this full source. The paired job remained unsuccessful because baseline I failed.

## Minimal repair

The old lookup calculation started with a closed `Array.ofFn` over 658 indices. The new body first proves exactly that lookup argument for arbitrary length `n`, arbitrary array `values`, arbitrary `f : Fin n → Nat`, and an equality `values = Array.ofFn f`. Its size proof and lookup congruence use the same pinned APIs as the old body while `n` remains symbolic. Only after this local generic proof is complete is it instantiated with 658, the literal transpose table and the existing parity theorem.

There is no new public theorem, changed statement, changed table, new finite certificate, option change, native decision procedure or cap increase. The two source-body regions are 514 and 623 bytes. Keeping the generated-array length symbolic is a resource-directed design; local source review cannot establish elaboration success or a runtime bound.

## Required next gate

After independent source review, an exact prefix through `transposeIndex_no_fixed` will retain the first eight statements in a distinct `Packing35.PatternPrefixKReview` namespace. Together with Geometry (23) and PhysicalSymmetry (37), the bounded diagnostic requires all three modules and all 68 reports, with the same 180-second prefix cap. No full 191-report retry is authorized by this preparation alone.

`verify_static.py` checks only exact source/provenance/inventory preservation and records its result. It does not invoke Lean or validate proof terms. The independent source review is retained verbatim as `SOURCE_REVIEW.json` when available. No network, solver, controls, leases or earlier frozen packets are touched.
