# Exact all-rank omitted-pair repair formula

Scope: lower construction only, not a solution of Erdos712.erdos_712. This improves the preceding common-core triple estimator in the same restricted equal-fibre construction, not necessarily the optimized catalogue.

Fix k>r>2, q=k+2, m=q-r and q equal fibres. Initially mark every repeated-label r-child missing; every repeated-label k-parent is thereby covered. Each distinct-label parent chooses its minimum-clock r-child among its distinct-label children, with one independent continuous uniform clock per labelled child. Mark these choices missing. The complement is K_k-free after blow-up; the mass of distinct-label r-children is (q)_r/q^r. Fix a distinct child c; identify its complement with [m]. A containing parent is specified by an omitted pair e in E=choose([m],2).

For any nonempty F subset E, let U(F) be the size of the union of the r-child sets of these parents (including c). Conditional on the clock of c being t, all F parents request c exactly when all U(F)-1 other child clocks exceed t. Thus this event has probability (1-t)^(U(F)-1). Integrating gives exactly 1/U(F). By finite inclusion-exclusion the probability c is never repaired is exactly

    H = 1 + sum_{empty != F subset E} (-1)^|F| / U(F).

For any candidate child d, put T=d\c. It belongs to the union iff some e in F is disjoint from T. The number of d having outside set T is choose(r,|T|), with impossible cardinalities assigned zero. Hence

    U(F)=choose(q,r)-sum_{T vertex cover of graph ([m],F)} choose(r,|T|).

The lower bound is d(k,r) >= (q)_r/q^r * H. The construction's expected density is exact; choosing a realization at least its expectation proves the bound. This is not a claim of optimality. The same argument for q>=k uses omitted (q-k)-subsets and hypergraph transversals in place of vertex covers.

For arbitrary repeated-fibre repair groups with independent initial absent probabilities z_d and shared clocks, conditional on c absent and clock t, let A_i be all competitors required absent by parent i (excluding c) and B_i subset A_i be competitors required to have later repair clock. For every nonempty subfamily F, the joint request probability is exactly product_{d in union A_i} z_d * (1-t)^|union B_i|. Inclusion-exclusion gives the exact conditional no-request probability, and its integral is 1 + sum_F (-1)^|F| product z_d/(1+|union B_i|) if this is the whole group. This general identity also permits bounded groups at fixed t, combined by conditional Harris before integration. No assumption of independence of overlapping requests. Numerical implementation here covers only the all-distinct q=k+2 case.

## Exact replay

For outside set T, its signature S(T) comprises omitted pairs disjoint from T. Histogram by signature with multiplicity choose(r,|T|); subset zeta transform yields zeta(M) = sum_{S subset M} hist(S), so U(F)=choose(q,r)-zeta(E\\F). All counts in the tested domain fit unsigned 32-bit integers, all polynomial coefficients and rational integrals use BigInt. Compare exactly with the preceding triple plus singletons bound for each of 24 cases r=3..8, k-r=1..4. Checked 203,160 nonempty parent subfamilies, 2,186 independent explicit child-union checks; 18 strict gains, six ties (gap one). The predecessor (5,3,7) numerator and denominator were reproduced. New (5,3,7) lower bound 2144475/4444594, gain 137914675029/16829810748520 against the same restricted predecessor. No claim against optimized full-partition records. No Lean formalization of the complete construction.
