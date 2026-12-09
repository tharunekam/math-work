# Sharp maximum length for a common odd prime in A154258 representations

The positive-step arithmetic progressions in the set of shifts
`Nat.fib s + Nat.fib t ^ 2`, with `2 ≤ s` and `2 ≤ t`, have maximum length **six**.
These indices include every positive Fibonacci value, since the first and second Fibonacci numbers coincide.
For every fixed odd prime `p`, the same maximum holds for the original representations
`p + Nat.fib s + Nat.fib t ^ 2` with at least one Fibonacci summand odd. It also holds when every input in the progression must be odd.

## Upper bound

Any progression longer than six contains its first seven terms. For a common prime, translating those seven equalities by the fixed summand gives a seven-term progression of positive Fibonacci shifts.

For a positive difference `d ≤ 30,000,000`, the seven terms span at most 180,000,000, below `Nat.fib 42`. The rectangle reduction produces witnesses `2 ≤ s ≤ 90` and `2 ≤ t ≤ 45` for each of the seven terms. This gives 3,916 candidate index pairs. Exact modular certificates modulo 50,849 and exact checks of the surviving possibilities exclude a seven-term progression. The starting value is unrestricted.

For `d > 30,000,000`, scaling by a power of the golden ratio places the terms in one of two rational grids. The scale exponent is at least 35. The grid proof requires five centers, a start and endpoint with normalized integer gap between 299,992 and 486,008, and three intermediate centers within the certified interpolation tolerances. The separately checked finite grid for each parity excludes this configuration.

## Attainment

The six consecutive shifts from 2 through 7 give the unrestricted lower bound. To obtain six odd inputs for any fixed odd prime `p`, add `p` to the following shifts. Every row uses two odd Fibonacci values, and successive shifts differ by 144.

| Shift | First index | Second index | Fibonacci values |
| ---: | ---: | ---: | --- |
| 98 | 11 | 4 | 89 + 3² |
| 242 | 13 | 4 | 233 + 3² |
| 386 | 14 | 4 | 377 + 3² |
| 530 | 11 | 8 | 89 + 21² |
| 674 | 13 | 8 | 233 + 21² |
| 818 | 14 | 8 | 377 + 21² |

## Reproduction

The complete source archive contains 218 Lean modules and a map recording the original source of every module. Its SHA-256 is `52171c9cec67be15d8e6f4b650c1f1ebfc6e29aef4d0a841e7bcacd0b3cdcba9`.
The checker requires Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

After restoring the pinned formal-conjectures project's Mathlib cache, run the standalone checker with a fresh output directory.

```sh
python verify_archive.py --archive global-maximum-lean-sources.zip --formal /path/to/formal-conjectures --out /path/to/check-output --lean /path/to/pinned/lean
```

## Native checker receipts

The clean-room job compiled all 218 source files from the sealed archive with Lean warnings treated as errors. The independent audit compared every checked file byte for byte, read 758 axiom prints covering 757 distinct declarations, and confirmed the eleven named endpoints individually. Both maximum statements for a fixed odd prime, including the restriction to odd inputs, use only `propext`, `Classical.choice`, and `Quot.sound`.

| Verification | Kernel source and receipt |
| --- | --- |
| Clean-room check of the full 218-module proof | [Native job 147948633482](https://github.com/tharunekam/math-work/actions/runs/48199723107/job/147948633482), [official raw receipts](receipts/48199723107/raw-checker.zip), [independent audit](receipts/48199723107/audit.json) |
| Separate build through the unrestricted positive and original fixed-prime maxima | [Native job 147912764574](https://github.com/tharunekam/math-work/actions/runs/48189346796/job/147912764574), [official raw receipts](receipts/48189346796/raw-checker.zip), [independent audit](receipts/48189346796/audit.json) |

The full proof's raw ZIP artifact is SHA-256 `9ed94007b565a1dd60ccf59c2fc979d902220baa05f2a338b06ba4c6e166251e`. Its compiled project-object ZIP is artifact `16238216008`, SHA-256 `d95cf65c37c50a3495e3d95e946a23b998ee927b10c4af324075faba02df4d1c`. The separately generated build checked the 216-module dependency closure of `MaximumOriginalProgression` and the additional original-parity small-step corollary `SevenSmallComplete`. Its 217 raw receipts contain 757 axiom prints for 756 distinct declarations.

For a source-by-source audit of the clean-room receipt ZIP, run the following command from this directory.

```sh
python audit_canonical_result.py --receipt-zip receipts/48199723107/raw-checker.zip --github receipts/48199723107/github.json --archive global-maximum-lean-sources.zip --output checked-audit.json
```
