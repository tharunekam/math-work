# Closed chart pullback: finite differentiability repair (2026-12-12)

Run [48950087017](https://github.com/tharunekam/math-work/actions/runs/48950087017/job/150554936703) compiled 123 modules with identical preceding pass records, then failed on the exact source blob `30ca8a6107c095082cdc0dce61804d28424f15cc` of W863ChartClosedPullback. The native diagnostic is the unsolved inequality `2 ≤ ∞` in `ℕ∞ω` and an unused simp argument. The artifact is 16607590599, digest sha256:d6c0a81a44688de9a299f81f0fbd488ee3a2f322629da06d2c092083029b89b2. All 313 native command records are archived in [native-receipt.json](../receipts/48950087017/native-receipt.json); independent ZIP replay has not been performed.

## Mathematical repair

Exterior derivative pullback naturality over ℝ requires only second-order smoothness of the chart. The pinned Mathlib theorem `contDiffAt_infty` converts the smooth chart hypothesis into the finite order `ContDiffAt ℝ 2 c.geom p`. Use that hypothesis in `closed_pullback_germ` with the reflexive order bound instead of trying to solve the extended-order inequality by simp. This does not modify any statement, assumptions, audit manifest, or checker. Candidate blob: `f3ef3eeee9bbcb8ccfeec30f492f505868d12f7f`. Await strict complete native replay before crediting the three declarations. No registered theorem is newly proved.

The resulting argument, conditional on an ambient form having the prescribed intrinsic pullbacks, would establish the registered off-diagonal test without global ambient closedness. Existence of those ambient extensions, intrinsic de Rham comparison, singular support, and divisor realization remain open in this work.

## Publication

W390 remains MERGED in its archived signed landing record 51395. Both canonical path requests returned 429 on this pass; H2's existing publisher intake still names the accepted blob. No filing was repeated. Independent five- and six-path census baselines were not changed.
