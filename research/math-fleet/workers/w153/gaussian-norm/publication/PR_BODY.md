## Problem

`WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1.H2.R1.H2` is the Gaussian-integer norm-fiber finiteness step in the weak BSD reduction. This submission supplies `proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1.H2.R1.H2.lean`.

## Proof

Embed the norm-n fiber into the product of two finite integer intervals via the real and imaginary coordinates. The identity for the Gaussian norm bounds each coordinate in the interval, and equality of both coordinates gives equality of the Gaussian integers.

## Verification

The canonical checker accepted `OMA.solution` against `3b80c66f41da36eb05ef8ca7f164926edea08519`, using Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The kernel reports precisely `propext`, `Classical.choice`, and `Quot.sound`. The submitted proof is 1,255 bytes with SHA-256 `de18030a69113349bd6bf6aab4d75c16e133fce5896ab47229970ff8d0b7ecc6`. [Checker run](https://github.com/tharunekam/math-work/actions/runs/47514048126/job/145655500430) · [Raw official receipt and archive](https://github.com/tharunekam/math-work/tree/f0e8feff42689ab68af572bdd15008a4485934cb/research/math-fleet/workers/w153/gaussian-norm/checks/run-47514048126) · [Independent proof review](https://github.com/tharunekam/math-work/blob/dd06c4b7936c6a1ad9ed6cbeb90ac95d0671df3a/research/math-fleet/workers/w157/gaussian-unit-sum/sibling-review/w153-corrected-review.json)

Credit: @tharunekam
