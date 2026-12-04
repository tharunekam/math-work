# Green14 dependency recovery

The 73 terminal dependency rejections in signed submission `7719e93de7a058b756cf5aac` map to 18 reductions and 55 positive leaf proofs. Each graph edge is backed by the archived verdict’s exact prerequisite path and the source Git blob in the retry manifest. Every recorded reduction hypothesis has one child. The common R2 reduction and its H1 proof were already canonical at the pinned base. The historical checker records, the new verification results, and any subsequent canonical landings are separate evidence.

| Wave | Reduction receipts | Immediate proof receipts |
|---|---|---|
| 1 | 11232, 11236, 11249 | 11177, 11178, 11179, 11180, 11181, 11186 |
| 2 | 11233, 11235, 11238, 11243, 11244, 11248 | 11182, 11183, 11184, 11185, 11187, 11188, 11189, 11194, 11195, 11196, 11201, 11202, 11215, 11216, 11217, 11218, 11226, 11227 |
| 3 | 11234, 11237, 11242, 11246, 11247 | 11190, 11191, 11192, 11193, 11197, 11198, 11199, 11200, 11203, 11204, 11205, 11219, 11220, 11221, 11228, 11229, 11230, 11231 |
| 4 | 11241, 11245 | 11206, 11207, 11222, 11223, 11224, 11225 |
| 5 | 11240 | 11208, 11213, 11214 |
| 6 | 11239 | 11209, 11210, 11211, 11212 |

## Wave three

The reduction phase adds the two accepted first-wave reductions and the six second-wave reductions to canonical `7d709da61b9f54d236127fe217cfd46d6ebdb04f`. The proof phase also adds the five verified third-wave reductions. Each job introduces its selected candidate alone. Source files are read from the immutable math-work archive at `b1fe5883a0074cd8cb7c83e687cd74edff2d3f29`. No source fork is needed.

| Third-wave reduction | Immediate proof receipts | Deferred reduction |
|---|---|---|
| 11234 | 11190, 11191, 11192, 11193 | None |
| 11237 | 11197, 11198, 11199, 11200 | None |
| 11242 | 11203, 11204, 11205 | 11241 |
| 11246 | 11219, 11220, 11221 | 11245 |
| 11247 | 11228, 11229, 11230, 11231 | None |

## Fresh receipt bindings

Six raw second-wave reduction verdicts are required. Four complete raw artifacts from run 47432706820 are now pinned at math-work commit `6e5bd371b009791f4c2caa693eaba8f593280cde` for receipts 11233, 11235, 11238 and 11243. The bindings for 11244 and 11248 remain null. A later receipt checkpoint can contain all six artifacts. Populate `wave2_receipt_evidence_commit` with one immutable math-work commit containing their raw artifacts. Each of the six `accepted_source_verdict` fields takes the actual Actions run number (`run`), triggering math-work SHA (`request_commit`), artifact directory relative to the checkout (`artifact_root`), and SHA-256 of the exact raw verdict (`verdict_sha256`). This permits successful files to come from different transport-repair runs.

The workflow’s receipt checkout covers `research/math-fleet/workers/w42/runs/green14-publication-20261204/wave2-recheck/official-results/`. Preserve the raw directory layout below each artifact root: `phase.json`, `summary.json`, and the receipt-number directory holding `source.lean`, `summary.json`, `verdict.json`, `official-check.invocation.json`, and `checker-policy.json`. The driver checks each bound input tree, source, official invocation, exact Lean target and hypotheses, accepted verdict and final audit nonce before staging a reduction. Review each raw artifact and its full SHA inventory before filling these bindings. The five reduction jobs must all succeed before any of the eighteen proof jobs can start.

## Positive closure after canonical landing

The common R2 has four obligations. H1 already has the archived positive proof at blob `9616f3a3e2f7d88720b3a3121cf170b9a3a83f8b`. If the exact remaining files are accepted positively and land, H2 closes after wave one, H3 after wave three, and H4 after wave six. With that evidence, the common R2 at `e54a83220f9c5802e87c2fc0f06f801618cce7df` proves `OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1`. The Green14 root has additional obligations. A direct accepted positive case proof can close that case earlier. Check any occupying canonical proof’s polarity before claiming closure.

Receipt 11229 preserves W10’s original candidate, SHA-256 `937326fe7c16afc999a46dd01b35ef33e5c3450a1dec8ac405d1d54113b02551` and blob `28d23ab585c0fa26bb6ed9f8e245f0cfdd089aff`. Its exact prerequisite is reduction 11247. The original handoff and signed submission remain attached in `recovery-dag.json`. Recheck ownership, ancestors, open PR paths and signed priority at filing time.

No hosted jobs or publications were initiated by this preparation.
