# Independent membership and the required near-determinism of a witness

Let X_i be independent Bernoulli variables of arbitrary deterministic means p_i in [0,1], and A their selected set. Write W_n for its unordered off-diagonal representation count, μ_n=E W_n, and V_n=Var W_n. The ordered count r(n) differs from 2 W_n by at most one.

**Theorem.** If limsup p_i < 1, the probability that r(n)/log n has a finite nonzero limit is zero. No smoothness, monotonicity, or rate of decay is required.

More generally, if there is positive probability of such a limit, then 2μ_n/log n tends to a deterministic c>0. For every fixed v>0 and γ>0, all sufficiently large dyadic intervals [N,2N) contain fewer than N^(1/2+γ) integers with V_n≥v log n.

### Calibration and aggregate size

Within one row the edges {a,b}, a<b, a+b=n, form a matching. Its indicators are independent, of means q_ab=p_a p_b. Thus V_n≤μ_n. Along any subsequence on which 2μ_n/log n tends to a finite L, take a sparser subsequence with summable reciprocals of log n. Chebyshev and Borel–Cantelli imply r(n)/log n→L almost surely there. Along a subsequence where the mean ratio tends to infinity, choose a further one with summable reciprocals of μ_n: there W_n/μ_n→1 almost surely. Using the deterministic liminf and limsup of the mean ratio gives the calibration assertion, even if the proposed limit was allowed to depend on the realization. On the event of a finite positive limit it must equal c.

Henceforth assume calibration. By counting all ordered pairs up to 2N in each coordinate and admitting all output sums up to 4N,

    P² ≤ Σ_{n≤4N} E r(n) = O(N log N),   P = Σ_{i≤2N}p_i.

The diagonal inequality here is p_i²≤p_i. Thus P=O(√(N log N)).

### Lower deviations on many rows

Suppose V_n ≥ v log n on a set S of rows in [N,2N). Fix K with μ_n≤K log n for large n. The edges with q_ab>1−v/(2K) contribute at most (v/2)log n to the variance. The remaining edges have total mean at least (v/2)log n. Set β=1−v/(2K)<1 (if v>K there are no such rows). Fix any sufficiently small δ>0, δ<v/4. Select a deterministic subset of those remaining edges with total mean in [δ log n, δ log n+1] by adding the edges in order. The probability that all selected edges are absent is at least exp(−C(δ log n+1)), with C=1/(1−β), since −log(1−q)≤q/(1−β) for q≤β. Independently the remaining edge count lies at most (δ/2)log n above its mean with probability tending uniformly to one, by its O(log n) variance. Consequently

    Pr(W_n ≤ μ_n−(δ/2)log n) ≥ const · N^(−Cδ).

Let T count these lower deviations over S. Harris's inequality for independent bits ensures nonnegative covariance between every pair of increasing threshold indicators. In particular, the covariance of two lower-deviation indicators equals the covariance of their complementary upper indicators; the latter is ≤Cov(W_n,W_m), because W_j=Σ_{k≥1}1_{W_j≥k} and all terms in the covariance expansion are nonnegative. This also applies when m=n.

For a fixed row n, each edge e of mean q_e is independent of disjoint edges. A distinct edge sharing one endpoint and having other endpoint i contributes covariance at most q_e p_i. Summing over all m in the shell, each such edge belongs to one row, so its total contribution for e is at most 2q_e P; the edge's own variance is at most q_e. Therefore

    Var T ≤ Σ_{n∈S}Σ_{m∈S} Cov(W_n,W_m) ≤ (1+2P)Σ_{n∈S}μ_n.

If |S|≥N^(1/2+γ), choose δ small enough that 2Cδ<γ. Chebyshev now gives Pr(T=0) = O(N^(−γ+2Cδ)(log N)^(3/2)). This is summable over the dyadic scales satisfying the lower bound for |S|. If there were infinitely many such scales, almost surely infinitely many rows would have normalized ordered count below c by a fixed amount. This contradicts convergence to c.

Finally, when limsup p_i<1 there is b<1 such that for all sufficiently large n each off-diagonal pair has q_ab≤b: its larger index is at least n/2. Then V_n=Σ q_ab(1−q_ab)≥(1−b)μ_n. Calibration makes every sufficiently large row a high-variance row. This proves the theorem.

### Consequence for deterministic rounding

For arbitrary p_i let B={i:p_i≥1/2}. For an off-diagonal pair let q=p_i p_j and z=1_B(i)1_B(j). If z=1 then q≥1/4 and |z−q|≤4q(1−q). If z=0 then q≤1/2 and |z−q|≤2q(1−q). Thus |r_B(n)−E r_A(n)|≤8V_n+1 including the diagonal. If V_n=o(log n) uniformly, B itself has the calibrated limit. For a putative independent witness with nonuniform variances, the argument instead controls this rounding on all but at most N^(1/2+γ) rows per dyadic scale, for any fixed error tolerance and γ>0. Removing the exceptional rows is a remaining mathematical requirement.

This is a written proof. It rules out independent sampling with marginals bounded away from one and quantifies the randomness permitted on other models. Deterministic sets have zero row variance; the argument alone does not decide Erdős 66.

### Consequence for the marginal probabilities

Fix u<1 and η>0. Outside at most N^(1/2+γ) rows of each large dyadic shell (take γ<1/2), the unordered sum of q_ab over soft edges q_ab≤u is less than η log n: otherwise those edges contribute at least (1−u)η log n to V_n. On the exceptional rows the entire mean is O(log n). Summing over the shell and then letting η decrease to zero shows that the total soft off-diagonal mean on [0,2N] is o(N log N), by geometric dyadic summation. The diagonal contributes O(N).

Let P_N=Σ_{i≤N} p_i. The upper bound above applies to P_N. Conversely, the sum of calibrated off-diagonal means over n≤N is of order N log N and uses only pairs with endpoints ≤N; hence P_N² is of order N log N. Each ordered pair with first endpoint i≤N satisfying p_i≤u and second endpoint j≤N has p_i p_j≤u. Comparing their total weight with the soft mass just bounded yields

    Σ_{i≤N, p_i≤u} p_i = o(P_N)     for every u<1.

Splitting at u, dividing by P_N and letting u increase to one gives Σ_{i≤N}p_i(1−p_i)=o(P_N). In particular, randomizing a nonvanishing fraction of the total expected membership mass with probabilities bounded away from one cannot produce a positive limit with positive probability. The estimate still permits individual nearly certain inclusions and all deterministic sets.
