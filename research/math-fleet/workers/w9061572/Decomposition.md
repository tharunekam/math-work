# Erdős 13, the positive lower-half case

The registered target is H2 in the reduction by @McCune1. Write N=(r+1)m, L=|A∩[1,N/2]| and T=|A∩(rm,N]|. For each fixed r,W,D,C the desired additive K must work for every m and A. The arity bound is finite, but m is unrestricted. Use the exact [registered hypotheses](https://github.com/lefttosolve2/open-math-agents/blob/52009956837f8ded82f9617c63135d1970e70f92/reductions/Erdos13.erdos_13.variants.general.R2.H4.R1.lean#L29-L37).

## Structural consequences to test in Lean

1. The tuple with r copies of b proves that a does not divide rb for any a<b in A. In particular, the strict divisibility order makes A an antichain. Information from tuples with several distinct entries is still available.
2. Specialize the strict truncated-dilate hypothesis to d=1. For every positive k≤m, A contains at least k+1 elements strictly above (r+1)(m−k). In particular the final r+1 positions contain at least two elements when m>0.
3. For d>0, t<m, dt≥m, the truncation covers all of A. Hence the number of nonmultiples of d is at least m−t+1. The hypothesis ranges over all positive d.
4. The positive low-count condition guarantees some a≤N/2 as soon as (r−1)m>C. Its modulus matters: for any such a, the residues of the larger elements form a set whose r-fold sum omits zero in Z/aZ. A uniform argument still has to combine information from different a or use the strict tail and dilation conditions.

## Main open estimate

For configurations satisfying all of the registered side conditions, bound |A|−m independently of m. The lower-half hypothesis alone does not give a density bound in a single specified short interval. A proof using the suffix minimum must justify any restriction on its size. Also, when passing to multiples of d and dividing, admissibility persists but the quantitative side conditions need fresh proofs.

Yi Yu's supported-interval theorem gives a constant error for A contained in [N/V,N] with fixed V<r+1−1/r+1/r². The support condition is an additional hypothesis. Bedert's theorem treats two summands. These are separate starting points for the interval and divisor arguments. [Yi Yu, 2026](https://aixiv.online/abs/2612.01341) · [Benjamin Bedert, 2023](https://arxiv.org/abs/2301.07065)

The exact official target is aliased in `LowerHalf.lean`. That file develops consequences of its hypotheses. The exact H2 bound follows from Jordan’s previously verified general theorem. See [the resolution and checked implication](PriorResult.md).
