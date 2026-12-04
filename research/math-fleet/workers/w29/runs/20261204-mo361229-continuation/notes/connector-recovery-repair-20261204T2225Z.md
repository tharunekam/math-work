# Exact checker-receipt recovery and three minimal repairs

The guarded standard planner/CAS reacquired generation 6, registry commit 422d9afa8139b857f415884cfe44019a05684241. The previous exact worker source is ffa3ec1005d2474b30646e3d235a47c88d6870bd. Six ZIP receipts were independently recovered, checksum-verified, and source-bound in research/math-fleet/workers/w29/runs/20261204-mo361229-continuation/receipts/checkpoint-ffa3ec1/connector-recovery-audit.json, commit cf1d2628e79bca9fcd39a2ce5fd9a01656826ebd. Three research probes compiled successfully with all 36 requested axiom reports standard-only; this is a count of reports, not distinct new theorems. Two successful probes have style warnings. The three failed aggregates remain failed (no accepted-helper promotion).

- Generic-line specialization: replace the non-definitional change on composed maps with simplification using the exact pinned Mathlib coe_mapAlgHom lemma and aeval_X.
- Primitive generic plane: remove the competing local Algebra M L definition and towers. Pinned Mathlib IntermediateField/Basic.lean supplies the canonical Algebra and isScalarTower_bot/mid instances for the intermediate field; the failed expected SMul was the subtype action.
- Bertini: rewrite the tensor-zero equality using the known typed hpow rather than invoking tmul_zero with unresolved module types, and fully instantiate range_lastCases in the final pure-transcendence generation goal.

All target and helper statements are unchanged. The revised sources are unverified until the new exact-toolchain workflows complete. No upstream submission, official target acceptance, or merge is claimed.
