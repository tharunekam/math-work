# Almost quadratic windows from a dense prefix and a stratified sparse set

Fix c>0. Let U(X)≥3X be integer valued for large integers X and satisfy U(X)=o(X²/log X). There are unbounded integers X_j and a single A⊂N₀ such that

    sup_{3X_j≤n≤U(X_j)} |r_A(n)/log n−c| → 0.

For any fixed 0<δ<1 the finite stage with U(X)≤X^(2−δ) satisfies r(n)=c log n+O_{c,δ}(1) throughout its window. The same absolute error can be preserved after freezing previous stages by choosing their terminal cutoff Y so that Y log X=O(X). The weaker condition Y=o(X) suffices for relative convergence. Here representations are ordered and include diagonals. No priority claim is made.

## Sparse strata and the mixed sums

Take P={0,…,X}. Partition the integers above X into consecutive strata, deciding the length at their starting point b as

    L_b=max(1, floor(2X/(c log b))).

Only build strata meeting [X+1,U(X)]; the last stratum may extend past U. Choose one element uniformly and independently in each stratum and call the resulting set B. For sufficiently large X all those lengths satisfy L_b asymptotic in order to X/log X uniformly, since log X≤log b≤2 log X. For x in a stratum starting at b we have, uniformly,

    1/L_b = c log x/(2X) + O_c(log²X/X² + 1/(X log X)).

Indeed flooring the length causes reciprocal error O(log²X/X²), and log x−log b≤L_b/b=O(1/log X). On any interval of integers J above X and ending by U, the actual count |B∩J| differs from the sum of the corresponding reciprocal lengths by at most 2, as only the two endpoint strata can be incomplete.

For 3X≤n≤U, each b∈B∩[n−X,n] supplies one unordered P+B pair, and P+P has none. The previous discrepancy estimate gives

    2|B∩[n−X,n]| = (c/X) Σ_{n−X≤t≤n} log t + O_c(1)
                   = c log n + O_c(1).

The last equality uses n≥3X, log(n/(n−X))=O(1), and the contribution of the extra endpoint is O(log n/X). This estimate is deterministic for all choices.

## Bounding B+B at every target

Let Z_n be the number of unordered off-diagonal pairs from B at sum n. A pair of distinct strata e={I,J} gives a Bernoulli event E_e that their selected points sum to n. If two different events occur, their strata are disjoint: at a fixed sum the chosen point in any stratum has a unique partner. No same-stratum off-diagonal pairs are possible. Thus the set of occurring events is a matching. Events whose strata are pairwise disjoint are mutually independent. Write µ_n=Σ_e P(E_e)=EZ_n. Summing over candidate point pairs from distinct strata and using their reciprocal lengths gives

    µ_n ≤ C_c n(log X/X)² ≤ µ := C_c U(X)(log X/X)².

For every positive integer k,

    P(Z_n≥k) ≤ E[binomial(Z_n,k)] ≤ µ^k/k! ≤ (eµ/k)^k.

The middle inequality follows by summing over matchings and enlarging that sum to all collections of k distinct events with the products of their marginals. There is at most one diagonal ordered pair, so r_B(n)≤2Z_n+1.

For U≤X^(2−δ) choose any fixed integer k>2/δ. The union bound over at most X² targets is o(1). This yields the uniform absolute error. For general U=o(X²/log X), write v=max(1,µ) and d=log((log X)/v). Then d→∞, d≤log log X, and k=ceil(log X/sqrt(d)) satisfies k=o(log X). Moreover log(k/(eµ))≥d−0.5 log d−1, so k log(k/(eµ))/log X→∞. The same union bound gives a choice with sup r_B(n)=o(log X) on the window. Adding the deterministic mixed term proves the finite-stage assertion.

## Freezing previous stages

Having fixed a previous prefix [0,Y], take X>Y with Y/X→0. In the next finite stage replace the full P on [0,Y] by those already fixed elements, fill [Y+1,X], and keep B up to U(X). Since n≥3X, a removed prefix point can participate only with B. At most 2|B∩[n−Y,n]|=O_c(1+Y log X/X) ordered representations are removed: the count follows from the lower bound on stratum lengths or from the reciprocal-length discrepancy. Later changes above U(X) cannot affect targets in this window. Choose X_j inductively as large as necessary and take the union of the fixed prefixes. This proves the assertion for one set.

## Limitation of prefix domination

Suppose r_A(n)≤C log U throughout [3X,U], where U≫X, and a positive constant times log U representations at every n∈[U/4,U/3] use a summand in [0,X]. All possible complementary terms lie in [U/8,U/3] for sufficiently large U/X. The square of the number of A-elements in that interval is O(U log U), because their ordered sums lie in [U/4,2U/3]. Hence the total number of ordered representations involving the prefix over the stated target interval is O((X+1)sqrt(U log U)). Comparing the necessary lower bound of order U log U gives U=O(X²/log U). Beyond this scale a substantial contribution from pairs above the original prefix is necessary. This restriction applies to prefix-dominated constructions, and leaves open the full Erdős 66 problem.
