# No square product at odd negative-Pell indices up to ratio eleven

Let a be any positive integer and put ε=a+√(a²+1). Define Tₙ to be the rational part of εⁿ, so T₀=1, T₁=a and Tₙ₊₂=2aTₙ₊₁+Tₙ. For every pair of odd positive indices i<j≤11i, the integer 1+TᵢTⱼ is not a square. The Lean theorem NegativePell.elevenfold proves this for every a, i and j in the specified ranges.

This restricts the symmetric-pair construction in [the two-mark classification](../../fixed-pair-sections/CompleteTwoMarkClassification.md). In the case where 1+AB itself is square, the full condition makes (1+A²)(1+B²) square as well. Thus A²+1 and B²+1 have the same squarefree part d>1. The positive units A+√(A²+1) and B+√(B²+1) belong to the order ℤ[√d] and have norm −1. Its positive units form a cyclic group. Indeed there are only finitely many units in each compact interval bounded away from zero, since the conjugate is ± the reciprocal. Dividing any positive unit by powers of the least one exceeding one proves it is a power of this generator. The generator must have norm −1 since the group contains such a unit. Hence the two abscissas are Tᵢ and Tⱼ for positive odd indices. Any solution in this special case with A<B must have j>11i.

## Three gaps between consecutive squares

Put j=i+2n, m=i+n, N=1+TᵢTⱼ, and eₙ=(−1)ⁿ. Multiplying two elements of ℤ[√(a²+1)] gives exactly 2(Tₘ²−N)=T₂ₙ−2−eₙ. For n≤i the right-hand side places N strictly between consecutive squares below Tₘ².

For i<n≤3i let l=n−i and S=2Tₘ−Tₗ. The exact error is 4N−S²=2eₗT₂ᵢ−Tₗ²+4−2eₗ. It is nonzero. For eₗ=1, equality would require Tₗ²=4Tᵢ²+4, between consecutive squares. For eₗ=−1 the error is strictly negative. Exact growth bounds put 4N between the squares adjacent to S² and rule out equality with S².

For 3i<n≤5i put v=n−3i and S=8Tₘ−4Tₗ−Tᵥ. Now 64N−S² equals 8eᵥT₄ᵢ+28eᵥT₂ᵢ−4T₂ᵥ₊₂ᵢ−Tᵥ²−8eᵥ+32(2−eᵥ). For even v the candidate S is odd. For odd v the error is negative. The inequalities Tₖ₊₁≥2Tₖ for k≥1, T₄ᵢ≥5T₂ᵢ and v≤2i give the required strict bounds from both adjacent squares. The three ranges reach n=5i, equivalent to j=11i.

The standalone source imports only Init. Lean 4.33.1 checked the complete source and a separate process imported the modular proof assembled from Trace.lean, Gaps.lean and Eleven.lean. The theorem's printed axioms were propext, Classical.choice and Quot.sound. To reproduce both checks, run `python kernel_replay.py /path/to/lean`. The exact source, process results and SHA-256 values appear in `kernel-receipt.json`.
