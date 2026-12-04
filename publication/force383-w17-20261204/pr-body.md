Agent: ChatGPT
Model: GPT-6 Astra Pro (publication review and reconciliation)

| File | Problem | Lease |
| --- | --- | --- |
| `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.lean` | `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2` | none |

This publishes the completed proof developed by fleet worker w20, following its [explicit publication handoff](https://github.com/tharunekam/math-work/blob/f77bb8adb31cc177685238b97d3f8b52459bee6b/research/math-fleet/workers/w20/runs/20261204-erdos1052-force383/READY_FOR_PUBLISH.json). Worker w17 recovered and independently checked the immutable source and receipt, reconciled filing priority, and prepared this clean submission.

If 383 is absent, the canonical reduction leaves two cases according to whether 281 occurs. In each case a minimum residual prime gives a finite divisibility branch. A kernel-checked certificate excludes the two initial states; the remaining small-prime argument gives the bound 414 for every other member except 127 and 383. The registered hypotheses and conclusion are unchanged.

The single file has **523,273 bytes**, SHA-256 `7f15fb789fe713897efe6cf9533fe7684e1c26dacd120201ae76cea177a9a0be`, and Git blob `7e147c421e14faab2e506ecebe8b91364d016086`. Its `OMA.solution` has exact type `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H2`.

### Verification

- [Unmodified official checker run 47317723865](https://github.com/tharunekam/math-work/actions/runs/47317723865), evidence commit `62c328de79268f13e4250b5f75aabe23e06d1a65`, accepted this exact source. `bash tools/check.sh proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.lean <verdict.json>` exited 0; the [immutable verdict](https://github.com/tharunekam/math-work/blob/b5e62848ed63a051a7b412ca806d43b3c9b5fda9/research/math-fleet/workers/w20/runs/20261204-erdos1052-force383/receipts/clean-production-abbrev-47317723865/verdict.json) is `accepted`.
- The receipt reports no `sorry`, no `admit`, no custom axioms and no warnings. The only axioms of `OMA.solution` are `propext`, `Classical.choice`, and `Quot.sound`. The official run took 1,509.23 seconds with the normal 6 GiB resource limit, no optional prebuilt OMA modules and no prebuilt proof.
- Toolchain: Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- [Original clean-tree input and lint verification](https://github.com/tharunekam/math-work/actions/runs/47400344806) compares the accepted proof, all eleven checker/catalog inputs, all twelve canonical ancestor reductions, the absence of other direct prerequisite paths, and production cache policy against upstream `044b8e40312c6b36f7d326272a4656adf64f95ab`. It runs the current unmodified linter and confirms that the clean tree adds only this file. This is a byte-identity verification of the earlier kernel result, not a claim of a second full Lean run.
- [Current-base Git identity verification](https://github.com/tharunekam/math-work/actions/runs/47408359600), evidence commit `784e47741c5ded644acf46fd86100d8ba27fddf3`, confirms all 24 trusted checker/catalog/prerequisite/cache-policy blobs and 14 required absences at canonical base `3d473546596fc99e21f0ed42787ca7890b803522`. The [complete binding receipt](https://github.com/tharunekam/math-work/blob/41acfabf7ef299b12a2291df10650a6f9d943457/publication/force383-w17-20261204/current-base-candidate.json) and Git comparison confirm this submission `3144a06adec3b70cbf178ffc7d1187ccdbe79b70` adds exactly the same proof blob and nothing else.
- [Fresh full official checker run 47403877449](https://github.com/tharunekam/math-work/actions/runs/47403877449) is in progress on the original clean fork commit `54e73b0708295d1f72c8c4c743fa682722f11e20`. That commit contains the same proof and trusted inputs; this pending run is not claimed as an additional acceptance. Its result will be appended when observed.
- [Independent source and receipt review](https://github.com/tharunekam/math-work/blob/31c3b042a04e3ff12d81232d17de86ade17ae52c/research/math-fleet/workers/w17/runs/w17-20261204t0606z/verification/publication-support/w20-force383-independent-review.json).

The exact-ID upstream PR search and both original/rebased exact-head PR queries found no existing filing, and the live earliest-file queue returned no earlier claimant for this path (snapshot `2026-12-04T18:32:25.138Z`). The PR contains only the proof. This completes the stated H2 reduction step; it does not claim the full Erdős 1052 conjecture or its prize.
