# Independent rank and scope review of the ten third-gap curves

The ten curves in `global2/third_gap_full.md` have an independent rank-upper
certificate in `third-gap-selmer-audit.json`. These were recomputed with the
separate elementary implementation `fixed_ratio_selmer.py`, using the
Elkies–Rogers 3-isogeny matrix, section 3 of
https://arxiv.org/pdf/math/0403116 . Trial division gives exact prime
factorizations and the character matrices use integer modular powers.

For the ten parameters in table order, the matrix ranks are

    4, 4, 5, 3, 5, 4, 6, 5, 7, 9.

In every case `rows + columns − 2*matrix_rank − 1 = 2`. Thus the ten rank
upper bounds do not depend on the new implementation of Eisenstein descent
in `third_gap_descent.py`. The positive lower Gram bounds on the two exhibited
points supply rank at least two, and the groups therefore have rank exactly
two.

The saturation argument was checked separately. In primitive homogeneous
coordinates a³+b³=Dc³ with positive cube-free D, any prime dividing both a
and b would not divide c and would force its exponent in D to be at least
three. Hence gcd(a,b)=1. The reduced denominator of
(a³−b³)/(a³+b³) is consequently divisible by D/gcd(D,2). The earlier
canonical-height error yields the stated positive uniform lower bound on
every nonzero lattice vector. Applying the planar Hermite inequality to the
full rank-two lattice and the upper Gram bounds on the known sublattice
gives an integer index less than two, hence exactly one in all ten cases.
There is no assumption that an incomplete subgroup is the full group.

The upper bound for a putative completing point follows from its exact
ordinate `(Ax³+B)/C`. The imposed height ordering H(x)≤H(r) gives
H(ordinate)≤max(|A|+|B|,|C|)H(r)³. The lower Gram eigenvalue then bounds
the sum of the squares of both integer coefficients. The complete signed
pair enumeration covers that bound and performs exact rational cube-root
tests on the reconstructed entry. The bounds range from 19 to 50; the
individual transcripts state each count.

The conclusion is a complete exclusion under the marked maximum-height
condition on these ten six-root cores. It does not exclude a third column
with larger height, a different horizontal pivot, or a grid outside these
cores. The new four-root attack in `global_after6` deliberately removes
that restriction by moving both added directions.

This review is ordinary mathematical evidence, not an official Lean root
checker receipt or a solution of the full problem.
