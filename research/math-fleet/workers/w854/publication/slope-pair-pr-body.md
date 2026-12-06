For the registered four-slope step of `OeisA247824.conjecture_2.R2.H2.R1.H1`, this batch proves that the 850th forward iterate from 1 reaches at least 1,868,322 for slope 16 and 5,439,831 for slope 17. It separates the slope 18 and 19 inequalities into one remaining child.

The proof certifies 352 exact strict prime counts using 180 segmented sieve blocks. Monotonicity of the registered iteration carries the two sequences of rank bounds to their 850th iterates. The segmented sieve and popcount are due to @tushargupta-hy. @tharunekam certified the rank queries and trajectories for @Wrosoly’s reduction of Khai-Hoan Nguyen-Dang’s counterexample to Zhi-Wei Sun’s conjecture.

## Files in dependency order

- `reductions/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.lean`
- `proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H1.lean`

## Verification

The unchanged upstream `tools/check.sh` accepted both files on clean commit `1300ed339558b8aa0fc77a799f1ee11759d65107`. The submission head `0ea91f842254fb05b15fbfe85f7df99a405f8038` has the identical full Git tree `ecab0b21e295d2119604840c44cdfaf40913fb42`. The base is `95b48576e02115942a4a824234977f27ad707ead`, with prerequisite reduction blob `3587af24ceed961c4b95d19f214bbf089f3fa1bb`.

Lean 4.33.1 checked the original signatures with Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The two checker commands exited zero. The source and original verdict blobs, full checker commands and timing appear in the receipts. [Stock check](https://github.com/tharunekam/math-work/actions/runs/47665426815) · [Source and receipt index](https://github.com/tharunekam/math-work/blob/eac6c20773299e900bfd2ee5abda117d81b62458/research/math-fleet/workers/w854/publication/slope-pair-intake-main.json)
