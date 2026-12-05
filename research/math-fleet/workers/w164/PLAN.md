# Nagell–Ljunggren classification for A323748.R1.H3

The registered target is the conjunction of the unscaled and scaled equations.
The canonical parent and exact H3 definition are in
https://github.com/lefttosolve2/open-math-agents/pull/179876 by @7fff-zip.

For an exponent at least three, proceed by a divisor equal to four or to an
odd prime. The unscaled fourth-power case lies strictly between consecutive
squares for positive x. Canonical A208242 PRs #157864 and #157886 by
@laurilehtinen contain the precise cubic classification following Tzanakis
and the exclusions for prime exponents at least five. The scaled cubic
follows from the same contributor’s application of Fermat’s theorem for
exponent three. Keep the source credits in the assembled submission.

For the scaled fourth power write x=3s+1. The equation becomes
3s²+3s+1=y⁴, or 4y⁴−3(2s+1)²=1. Apply the coprime factorizations
of Zhu Huilin, “On Perfect Squares of the Sums of Power of the First n
Integers,” Journal of Xiamen University (Natural Science), 47 (2008),
464–470, Lemma 1. Splitting two products into a square and three times
a square gives odd A,B with 4y=A²+3B² and
9(A²−B²)²=8(A⁴−1). A final coprime factorization forces A²−1 to be
a square and yields A=B=y=1. Reassemble and check the full H3 signature
with the repository checker.
