## Mathematical result

This batch advances the two remaining large inputs in the registered finite endpoint obligation `OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4`. It includes their common prerequisite, then splits each endpoint calculation into four sieve contributions. For each endpoint the Lean proofs establish the quotient sum, the large-prime contribution, and the ordinary-leaf identity. The middle special-leaf sum remains open at each endpoint.

| Endpoint | Proven quotient sum |
| ---: | ---: |
| 11,092,009,835,083 | 272,207,163,267 |
| 30,110,134,441,897 | 714,256,494,025 |

## Submitted sources and checker receipts

Each row links to its original accepted stock verdict. All nine sources passed the upstream checker with exit status zero. The recorded axiom sets are contained in `propext`, `Classical.choice`, and `Quot.sound`. The original raw logs preserve the nonfatal linter diagnostics.

| File | Accepted verdict |
| --- | --- |
| `reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.lean` | [Receipt](https://github.com/tharunekam/math-work/blob/cce6d6951f0a649a1f9499ccca9842f6050d667b/verification/oma-publication/receipts/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.json) |
| `reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.lean` | [Receipt](https://github.com/tharunekam/math-work/blob/cce6d6951f0a649a1f9499ccca9842f6050d667b/verification/oma-publication/receipts/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.json) |
| `proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H1.lean` | [Receipt](https://github.com/tharunekam/math-work/blob/cce6d6951f0a649a1f9499ccca9842f6050d667b/verification/oma-publication/receipts/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H1.json) |
| `proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.lean` | [Receipt](https://github.com/tharunekam/math-work/blob/cce6d6951f0a649a1f9499ccca9842f6050d667b/verification/oma-publication/receipts/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.json) |
| `proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H4.lean` | [Receipt](https://github.com/tharunekam/math-work/blob/cce6d6951f0a649a1f9499ccca9842f6050d667b/verification/oma-publication/receipts/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H3.R1.H4.json) |
| `reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.lean` | [Receipt](https://github.com/tharunekam/math-work/blob/cce6d6951f0a649a1f9499ccca9842f6050d667b/verification/oma-publication/receipts/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.json) |
| `proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H1.lean` | [Receipt](https://github.com/tharunekam/math-work/blob/cce6d6951f0a649a1f9499ccca9842f6050d667b/verification/oma-publication/receipts/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H1.json) |
| `proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H2.lean` | [Receipt](https://github.com/tharunekam/math-work/blob/cce6d6951f0a649a1f9499ccca9842f6050d667b/verification/oma-publication/receipts/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H2.json) |
| `proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H4.lean` | [Receipt](https://github.com/tharunekam/math-work/blob/cce6d6951f0a649a1f9499ccca9842f6050d667b/verification/oma-publication/receipts/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H4.json) |

The base is canonical commit `d49f75dd9032132ba382db186767c9ce7b3b7938`. Its registered ancestor is `reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.lean`, blob `ef16c23edab3e656240a53630b59f6b570b7de88`. The clean fork head is `72310135377ca915515d5737e67ac2c4f792e329`, with tree `9f1dd2ad7e6e98133faf7cbd1718d0b0411298f9`. Its complete diff contains the nine Lean files above. [Clean fork readback](https://github.com/tharunekam/math-work/blob/51bfb58b9eea22b1dba63ba8c2d6281d2db69531/research/math-fleet/workers/w844/publication/eight-clean-fork.json)

The original receipts pin Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. A fresh stock replay of the complete fork tree is queued in run 47602215669. [Fork checker replay](https://github.com/tharunekam/math-work/actions/runs/47602215669)

## Attribution

@tushargupta-hy developed the underlying segmented-sieve and modular identities. @VestigeClub contributed the registered endpoint reduction for Khai-Hoan Nguyen-Dang’s counterexample to Zhi-Wei Sun’s conjecture. @tharunekam computed and formalized these absolute prime-counting contributions. Each file retains its original attribution.
