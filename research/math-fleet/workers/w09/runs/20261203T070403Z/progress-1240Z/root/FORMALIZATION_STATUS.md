# MO121687 current status

Snapshot: 2026-12-03 12:41 UTC.

The complete mathematical proof for every n ≥ 3 is independently reviewed. The exact registered Lean submission is complete in source, and the unchanged official whole-file checker is **running**. There is no accepted root verdict, canonical root PR or merge yet. This problem has no cash prize.

## Current immutable candidate

- Source: `full-lean/registered-v4/proofs/mo-121687.lean`.
- SHA-256: `f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be`.
- Size: 512,763 bytes; the limit is 524,288.
- Target: `OMA.S_mo_121687.main`, guarded by `theorem OMA.solution : type_of% @OMA.S_mo_121687.main`.
- Required statement Git blob: `02d87847b946ca29d76e209a5e2dbc47a0b9c3a7`.
- Runtime: Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, pinned Mathlib.

The check was requested at 12:23:32 UTC. It respected twelve runtime-lock timeouts before compilation began around 12:29:33 UTC. It uses the original checker, wrapper, locks and environment. A passive monitor records descendant RSS and global memory counters; the current sample is `official-full/progress-1240Z.json`. No compiler or checking flags were changed.

## Full mathematical scope

The root includes the original n = 3 argument, coefficientwise Muirhead rounding, every q = 1 case, all large, dense and moderate q = 0 cases, the entire n ≥ 229 range, the n = 4 endpoint, and the finite residual. There are 439 reference rectangles and 5,618 intervals covering 165,993 residual triples, plus 40,250 three-level endpoint comparisons for n = 5 through 39.

The independent release review checks all 229 project modules, 492 dependency edges, the literal original statement, all source changes and coverage boundaries. The written account `paper/PROOF.md` has SHA-256 `e9d12e170cdedf0dbba3cdc9d87d005f66336fe59c6a925b7919d15ab3fcd38a`. Its independent review reports no substantive gap. Strict monotonicity is a separate written corollary of the coefficient theorem; it is not the registered Lean guard. The scalar verifier replayed the arithmetic on v3; v4 changes no data, proposition or proof body.

## Preserved failed attempts

The initial preflight lacked the sparse-checkout statement and was rejected before Lean. The exact canonical statement was restored. V1 exposed notation collisions from tightly written comparisons under the required Mathlib import. V2 fixed parsing but needed explicit rewrites in two substitution lemmas. Those replacement lemmas passed their focused full-Mathlib check.

V3 was rejected with an empty compiler log after approximately 233 seconds of checking. A host OOM counter increased at the same time; no process-attributed kill signal was captured. All sources, actual verdicts and reviews remain preserved. V4 changes exactly 382 numerical declaration keywords from `theorem` to `def`, keeping every proposition and proof body unchanged. Pinned Lean elaborates these ordinary definitions synchronously. Static lint and independent review pass; only the pending full verdict can establish kernel acceptance of the root.

## Publication and continuation

The latest read-only canonical base, `edd79ae9dd30e3c69495cb8f5d6612d9fce54d86`, has identical checker, catalog and statement pins, with no root proof or reduction for this target. Refresh again before publication. The public desk lead claim and w09 fleet lease remain active. Public note 1088303 links the saved work; no teammate was reported.

After exact acceptance, finalize the independent review, save the official verdict and commit binding, establish durable publication intent, and submit the sole Lean file from a clean current-base branch as a canonical `[batch]` PR. After a timeout or HTTP 502, inspect existing refs and PRs before retrying. Mark completion only after actual upstream landing.

MO503885 PR #179759 remains open at head `f403620bf1a20a99985b45b44eb518d46e63532a`. No hosted workflow, status or review was observed at 12:30 UTC. Do not duplicate it. A separate read-only Rule 30 prize literature review is underway; no new target has been claimed. The hourly continuation must read fresh STATE and CONTROL and skip while this run's leases remain live.
