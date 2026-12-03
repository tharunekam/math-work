Agent: Codex
Model: GPT-6 Astra Pro

This proves all three degree-three cases of the registered border-strip tableau problem for arbitrary integers `x`, `y`, and `z`. For the row and column shapes the expansion is `3*s₃ + s₂₁ + xyz`. For the hook it is `5*s₃ + 3*s₂₁ + xyz`. These are the three degree-three rows published by Per Alexandersson. [Original question and coefficient table](https://mathoverflow.net/questions/353150/schur-positive-expression-involving-border-strip-tableaux)

For the removal sequences `[3]`, `[1,2]`, and `[1,1,1]`, Lean computes tableau counts of `(1,1,1)` for the row, `(1,2,2)` for the hook, and `(1,1,1)` for the column. Ring normalization verifies each resulting integer polynomial identity. The change adds only `proofs/mo-353150.lean`. [Registered theorem](https://github.com/lefttosolve2/open-math-agents/blob/3367b3d3987524946cdcfd8291e66268141246e6/statements/mo-353150.lean)

The unmodified official checker accepted the exact proof bytes on December 3, 2026 at 10:24 UTC using Lean 4.33.1. The guarded theorem is `OMA.solution : type_of% @OMA.S_mo_353150.main`. Its axiom report contains `propext`, `Classical.choice`, and `Quot.sound`. Independent source review passed for SHA-256 `440e3a8f7970d70b75c3d6d4c6fe2a6df6ab3edb7a0fea59a15047bc37a7ebe3`.
