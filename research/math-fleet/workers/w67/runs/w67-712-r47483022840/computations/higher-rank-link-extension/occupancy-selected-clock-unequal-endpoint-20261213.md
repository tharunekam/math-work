# Unequal-priority parent pairs and global residual matching (all ranks)

This is a selected-clock repeated-fibre lower construction refinement, not an upper/forcing result. Fix a selected labelled child and its clock t. The blocker bits are independent at fixed t as in the published pair-overlap theorem. Allow the two containing parents to have different partition types, priorities and blocker counts. Let C denote the common-blocker absence product, and B1,B2 the exclusive absence products. Marginals R1=C B1, R2=C B2. Then exactly

    P(neither requests) = 1-R1-R2+C B1 B2
      = (1-R1)(1-R2)+C(1-C)B1 B2.

For C>0 and Ri<1, the relative excess is

    delta = R1 R2 (1-C) / [ C(1-R1)(1-R2) ].

It is nondecreasing in either Ri and nonincreasing in C (independent arguments). Hence directed lower marginal and upper common products give lower excess bounds. When C=0 or Ri=1 take the conservative zero relative correction; the exact absolute identity still applies.

## Unequal-exponent endpoint theorem

Set v=1-p_j*t. For any two fixed parent priorities, R_i=A_i v^e_i and C=D v^f with 0<=A_i<=D<=1 and 0<=f<=min(e1,e2), because common blockers are subsets of each parent's blockers. On the positive interior where delta>0 and C<1, put s=log v,

    x_i=e_i/(1-R_i), y=f/(1-C), X=x1+x2,
    L=d log(delta)/ds=X-y.

Then dx_i/ds=x_i^2-e_i*x_i and dy/ds=y^2-f*y, also valid for zero exponents. Direct expansion gives the exact identity

    dL/ds - (X+y-f)L
       = -2*x1*x2 -(e1-f)*x1 -(e2-f)*x2 <= 0.

For any compact interval in this domain, multiply L by the positive integrating factor exp(-integral(X+y-f) ds). Its derivative is nonpositive. Thus L cannot change from negative to positive: delta is nondecreasing then nonincreasing, possibly with a plateau. In particular the minimum on any closed interval is at an endpoint. If a marginal is identically zero or C identically one, the gain is zero; at singular endpoints use zero as a conservative bound and retain the mixed-endpoint fallback. Otherwise extend by continuity where finite. This does not require equal exponents or equal marginal prefixes.

## Global residual pairing

Run the published dyadic matching inside each fixed occupied-label assignment and occupancy multiset. With W_j words in profile j, it preserves floor(W_j/2) pairs and leaves W_j mod 2 words. Order all residual parents canonically (e.g. lexicographic occupancy word), pair adjacent residuals, leaving at most one globally. The preceding unequal-parent theorem applies across the profiles, including different priority orders: common blockers must be counted as the intersection of actual eligible blocker sets, not all shared children. Conditional Harris applies to the resulting disjoint blocks (not requiring independence between blocks). This gives exactly floor(sum W_j/2) pairs overall, preserves every prior pair, and has no smaller real-valued survival lower bound. Explicitly, for any interval, multiply the previous paired survival estimator by the product of (1+delta_lower) over new pairs. All factors >=1. A new pair with both positive marginals, a positive-probability common blocker, and positive singleton survival yields strict pointwise improvement; a positive-length interval with positive baseline integral yields strict integral improvement. The count is optimal globally for cardinality, not for weighted survival. No new numerical density certificate is claimed until the actual reverse-incidence residual pairs are enumerated and the directed replay is performed.

Exact finite regression: {"pairs":343,"physical":2744,"intervals":267540,"interior":445900,"strict":65175,"slope":74137,"matching":10000}. Independent Bernoulli enumeration, exact rational endpoint and derivative identity checks and abstract residual-mass checks. This is a mathematical proof with finite regression, not a Lean proof; existing native endpoint repair request is preserved. Root IN_PROGRESS.
