# Adaptive repair packing by dimension-free independent masks

Written mathematics, with independent finite replay; not an unrestricted proof or a kernel certificate. This extends the fixed-direction conditional block budget of priced_cofinal_blocks.md to adaptive repair families with bounded fractional vertex load, under a restriction on the edited opposite pairs. Neither endpoint proximity nor a common set of internal axes is assumed.

## Universal row masks

Let k>=1. There is a distribution on independent sets J of the site cube Q_m, for every m>=0, such that every specified independent set S of size <=k is contained in J with probability bounded below by a strictly positive constant depending only on k, not on m or S. More generally the same bound works simultaneously for independent patterns in any number of distinct row/sign masks, with total size <=k.

Set R=max(1,6 binom(k,2)) and q=1/(R+1). Assign every site coordinate independently to a uniform bin in {1,...,R}. Project a site to the vector of mod-two bin sums in Q_R. Each unit flip projects to a unit flip. For two sites at even distance their projected difference has even weight, so cannot be adjacent. For sites at odd distance d>=3, the difference distribution is a d-step simple random walk W_d on Q_R starting at zero. The probability of weight one is R Pr(W_(d+1)=0). The latter return probabilities are nonincreasing at even times: by the character expansion they equal 2^(-R) sum_{A subset [R]} (1-2|A|/R)^(d+1). Thus the weight-one probability is at most the three-step value (3R-2)/R^2 <=3/R. The formula at three steps follows by counting triples with all indices equal or exactly two equal. This also holds at R=1.

An independent specified pattern can have coincident projected vertices, which is harmless. A union bound over all within-mask unordered pairs, at most binom(k,2), shows probability at least 1/2 that all projected patterns are independent. Independently for each row/sign mask, mark every Q_R vertex with Bernoulli(q) and retain it only if none of its R neighbors is marked. The retained set is independent; its inverse image in Q_m is independent, because every unit flip projects to a unit flip. Conditional on an independent projected pattern of size t, the event of marking its vertices and unmarking all their neighbors has probability q^t (1-q)^|N(S')| >= [q(1-q)^R]^t. Across all masks the total t is at most k, so the common survival probability is at least

    c_k = (1/2) [q(1-q)^R]^k > 0.

The same proof allows common or independent coordinate-bin projections across masks; marks across distinct masks must be independent. If the specified patterns are monochromatic in the site parity, simpler independent random parity phases give survival >=2^(-k). Our construction also handles patterns of both parities with distance at least three.

## Actual square-free repair packing

Fix a square-free graph G in Q_n, n>=2. Write Phi(G)=e(G)-4 lambda Z(G)/(n-1), lambda>=0, where Z counts geometric empty squares. Let Delta be max Phi - Phi(G), in raw edge units. A repair R is a square-free graph G_R differing on a finite set of physical edges; its support V_R is the set of endpoints of changed edges. Assume its raw gain g_R=Phi(G_R)-Phi(G) is nonnegative and its changed edge count is <=k. In each axis, its additions must form an independent pattern in the transverse site cube: no two added edges are opposite sides of one coordinate square. When lambda>0 also impose the analogous condition on deletions. This is a restriction on each individual repair, not on pairs of distinct repairs. For lambda=0 there is no deletion restriction, and only the number of additions needs to be bounded by k (the vertex support bound below still applies).

Give each axis and sign an independent random universal row mask as above; retain a repair if each of its added edges is in the corresponding addition mask and (for lambda>0) each deletion is in the corresponding deletion mask. Every repair is retained with probability at least c_k. Consider any vertex-disjoint subfamily of retained repairs and apply all its changes at once.

Square-freeness: if a new full square arose, its new edges must include additions by at least two distinct repairs, because each single repair is square-free. Edges changed by distinct repairs cannot share a vertex, so these two additions must be opposite edges of one direction. The corresponding common row mask is independent, impossible. Edge count gain is exactly additive.

For lambda>0, a square meeting changes from two repairs must have exactly two changed edges, opposite sides belonging to distinct repairs (any third changed edge shares an endpoint with the other repair). They cannot both be additions or both deletions by the two independent masks. For one addition and one deletion, the original square is nonempty because of the deletion edge and the combined square is nonempty because of the addition edge. The addition alone does not change vacancy; the deletion alone either does not change it or creates a vacancy. Thus the combined vacancy change is at most the sum of the individual changes, square by square. Squares changed by one repair have equality. Consequently the combined raw gain is at least sum g_R. No assumption about the surrounding unedited rows is needed.

In particular, for any vertex-disjoint collection of qualifying repairs, sum g_R <= Delta/c_k, by taking the expectation of the simultaneous retained collection. The same bound with c_k replaced by 2^(-k) holds for phase-consistent edits.

## Adaptive weighted packing

For a finite family (not necessarily disjoint) let nonnegative weights w_R satisfy the fractional vertex-load constraint

    sum_{R: v in V_R} w_R <= 1   for every vertex v.

Discard empty support or zero-weight repairs (the empty support has gain zero). Use independent exponential clocks of rates w_R, and select those repairs whose clocks are the earliest among all repairs with intersecting vertex support, including themselves. The selected repairs are vertex-disjoint. Each R is selected with probability w_R / sum_{Q: V_Q intersects V_R} w_Q, at least w_R/|V_R| by the vertex-load constraint. This follows by integrating the exponential densities (ties have probability zero). Independently use the universal masks and keep only selected compatible repairs. Their simultaneous gain is at least their summed gains, whose expectation is at least c_k sum_R w_R g_R/|V_R|. Every outcome is a square-free graph and hence

    sum_R w_R g_R/|V_R| <= Delta/c_k.

If |V_R|<=B, then sum_R w_R g_R <= B Delta/c_k. This applies to repairs with adaptively chosen direction sets, multiple disconnected support pieces, or arbitrary bounded edge changes, rather than just the fibers of one fixed coordinate block. At zero price with no bound on the number of deletions one needs a separate bound B on support size. If disjointness is already given, the preceding sharper bound dispenses with the factor B.

At a fixed price and at the cofinal almost-optimal conditioned facets of priced_cofinal_blocks.md, Delta/K=o(1), K=2^(n-1). Thus for fixed k,B and epsilon>0 every fractionally packed family of the above repairs with gain >=epsilon has total weight o(K), uniformly over all such families and over the good conditioned facets. Equivalently a positive normalized packing of these adaptive improvements is impossible along that extremizing sequence. The same conclusion holds for unpriced absolute facet stability. For a chosen family with load bounded by L, divide unit weights by L; hence if L is bounded the number of positive witnesses is o(K). This supplies a local-stationarity test that is insensitive to the number of possible coordinate blocks.

This does not assert that every vertex admitting some adaptive improvement has such a bounded-load family, nor that the individual repair restriction is necessary for general coverage. In particular a repair adding two opposite edges cannot survive an independent row mask, and there is no claim of density control without those hypotheses. The result is a necessary condition, not a construction of a low-vacancy extremizer or a proof of CofinalSparseWitnesses.

## Finite replay

The companion script checks exact integer bin-walk transitions, their parity and monotonicity, literal hash assignments, and the exact Bernoulli marking event count at probability one half. It enumerates all Q2 and Q3 square-free graphs and all pairs of vertex-disjoint changes of at most three edges per repair; Q4 has 24 deterministic greedy samples and at most two changed edges per repair. It scans actual squares, verifies the combined square-free and vacancy superadditivity inequalities for compatible masks, and records counterexamples when the addition or deletion mask condition is dropped. The fractional-clock inequality and the general probability proof above are written mathematics, not inferred from these finite tests.

Exact connector-side output: {"schema":1,"hash_walk_checks":496,"hash_literal_checks":28,"mark_pattern_checks":45,"graphs":{"2":15,"3":2902,"4":24},"repair_checks":687489,"disjoint_pairs":2949397,"unpriced_combinations":2123903,"priced_combinations":1431477,"strict_vacancy_superadditivity":242559,"positive_pair_gains":133069,"addition_only_vacancy_failures":169852,"unmasked_full_failures":144546}.
