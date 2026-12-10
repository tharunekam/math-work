# Median gap and a necessary physical scale for full-copy amplification

This sharpens the small-prime threshold using the entire distribution of the actual gap fingerprints. Keep the unit-base hypothesis, write X=max N(a), S=prod p_j^c_j, M=prod(c_j+1), and n=M*n0. Assume M>=2. For any nonzero gap d the combined ideal has norm W(d)=prod p_j^d_j. The circle/lattice-row bound gives at least
    n0 / (4 sqrt(X/W(d)) + 2)
distinct attained labels in a fixed pinned row from copy 0 to copy d. Each horizontal lattice row after rescaling the ideal coset intersects the circle in at most two points, and the disk has diameter 2 sqrt(X/W(d)). Distinct gap categories are disjoint by the exact valuation argument. Thus this lower bound may be summed, not just used as an upper envelope.

The involution d -> c-d on the full gap box satisfies W(d)*W(c-d)=S. At least M/2 gap vectors have W>=sqrt(S), all nonzero since S>1. Summing only these rows gives
    K/n >= 1 / (8 sqrt(X)/S^(1/4) + 4).

In particular, for any sequence of full-copy unit-base constructions with n tending to infinity and K=o(n/sqrt(log n)), necessarily
    X / (sqrt(S)*log n) -> infinity.
Indeed, multiply the lower bound by sqrt(log n); its convergence to zero forces the denominator divided by sqrt(log n) to diverge. Squaring the resulting necessary divergence of sqrt(X)/(S^(1/4)*sqrt(log n)) gives the claim. If X<=C sqrt(S) for an absolute C then there is already a uniform linear lower bound. This applies to every actual choice of buffer rotations (no genericity) and allows small primes with large exponents. It is a necessary condition on base physical scale, not a sufficient construction or a theorem about arbitrary masked index boxes.

For a fixed or varying independent target period Q, the full-copy lift has physical squared radius S X and period Q S. A strictly subperiod family with X/(Q² S) tending to zero is compatible with this necessary lower scale, so the argument does not rule out all sparse unit-base masks. In particular adding a few small primes and choosing many arbitrary index signs is still a separate open direction; the median argument uses every gap in the full index box. No asymptotic compression has been proved.
