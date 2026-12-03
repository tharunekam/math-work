# MO121687 exact-root release status

Snapshot: 2026-12-03T12:06:27.619903+00:00

The complete original all-n>=3 conjecture has a complete independently reviewed mathematical proof and a concrete 514082-byte Lean submission. The exact-root official check of revision2 was REJECTED after205.452 seconds on2026-12-03T12:07:44Z. Parsing is fixed; three polynomial-evaluation proof steps require controlled rewrites under the full Mathlib import. Revision3 is being prepared. There is no accepted exact-root verdict, canonical PR or merge for this problem yet. MO121687 has no cash prize.

## Exact candidate

Target: `OMA.S_mo_121687.main`. Submission path: `proofs/mo-121687.lean`.
Prerequisite: `statements/mo-121687.lean`, Git blob `02d87847b946ca29d76e209a5e2dbc47a0b9c3a7`.
Revision2: `full-lean/registered-v2/proofs/mo-121687.lean`, SHA256 `62fbaa9dace0c627589baea672890b55f2d4de2733541bfd7b3601471d66b587`.
Its exact guard is `theorem OMA.solution : type_of% @OMA.S_mo_121687.main`.

## Verification history

The generic all-parameter proof machinery has Lean receipts with only standard axioms. All concrete finite proof scripts are included in the final source. Standalone checks covered383/439 packed records and most endpoint and coverage leaves; the whole-file official checker is the authority for all remaining leaves and their root composition.

Attempt0 was a rejected static preflight caused by a missing sparse-checkout statement; it was restored verbatim from canonical main. Attempt1, source4de82942, passed static lint but failed full compilation after402.582 seconds. Required broad Mathlib imports activated relation-notation tokens that collided with tightly spaced comparisons. Both failures and original sources are preserved under `official-full/attempt0-preflight-missing-statement/` and `official-full/attempt1-4de82942-parsing/`.

Revision2 inserts exactly597 ASCII spaces outside comments and strings, with no other byte change. It passes unchanged official static lint and an independent root spacing comparison. The full official check started2026-12-03T12:04:18Z against canonical base44a1159e8f69cbc6cfe55a29d78b653311f39c25, Lean4.33.1, pinned Mathlib/FC and unchanged checker/runtime. A real rejected verdict must be preserved, never retried as a lock timeout.

## Full mathematical scope

The inlined R1 reduction covers n3 directly. Muirhead rounding proves H1. H2 uses top-group averaging: q1 for every parameter, q0 g>=40, dense and moderate analytic branches, complete n>=229 coverage, finite middle grids and three-level endpoint polynomials. Dimension4 is unconditional. For n5..39,40250 endpoint coefficients close the terminal3-variable check. The active439 finite references and5618 intervals cover165993 residual parameter triples. The precise generic proof and finite data are kernel proof scripts, not trusted Python output or custom evaluators.

Prior independent source/release and numerical audits are preserved. The earlier R1 by UlteriorAI, original question and statement contributors are attributed in the source and proof map. No claim of global historical priority is made.

## Finish criteria

Inspect the exact full checker verdict and transitive axioms. Repair actual errors if any, making a new immutable candidate each time. On acceptance, refresh canonical main, public desk and exact-file pending PRs; produce a sole-file clean [batch] submission based on current lefttosolve2/open-math-agents:main, pushed to tharunekam/open-math-agents. After any502 or timeout, read existing refs/PRs before retry. Record canonical completion only when the proof lands upstream. Existing MO503885 PR179759 was open/unmerged at this snapshot and must not be duplicated.

The revision2 rejected receipt/verdict are preserved in official-full/attempt2-62fbaa9d-simp/. The complete zip snapshot at12:06:27 predates this result; the separate immutable attempt2 files supplement it.

## Revision4 memory repair — 2026-12-03T12:24:17.600154+00:00

Revision3 (c609e2ed) preserved the mathematical statements and repaired the substitution lemmas; the exact replacement proofs passed a focused full-Mathlib kernel check. Its whole-file official check rejected with empty compiler output at12:17:17Z. The host-global OOM counter rose27to28 at the same time; no process-level kill signal was captured, so resource exhaustion is a leading hypothesis, not established solely by the counter. The full rejected source, receipt and review are preserved.

Revision4 `full-lean/registered-v4/proofs/mo-121687.lean`, SHA256 `f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be`,512763 bytes, changes exactly382 numerical proof declaration keywords from theorem to def. All proposition types, proof bodies, other bytes and the final guarded theorem are unchanged. Pinned Lean's ordinary theorem declarations elaborate asynchronously, whereas ordinary definitions elaborate synchronously. This schedules the same kernel reflection serially. No checker, trust setting, environment flag, additional source option, custom evaluator or peer-resource change is involved. Official static lint passes; the unmodified whole-file checker started12:23:32Z with a passive descendant-RSS monitor. Status remains pending until that exact run actually succeeds.

A human-readable complete mathematical account and independent scalar certificate verifier are now in paper/PROOF.md and paper/verify.py. The verifier succeeded onv3. The written strict-monotonicity corollary is separate from the registered Lean coefficient theorem. Fresh canonical base edd79ae9dd30e3c69495cb8f5d6612d9fce54d86 has identical checker/lint/catalog/prerequisite blobs and no proof/reduction files for this target. Exact-file pending map excluded other authors at12:07:12Z; the fresh GitHub search found only the attributed incomplete R1 PR110491. Refresh all of these before any submission.
