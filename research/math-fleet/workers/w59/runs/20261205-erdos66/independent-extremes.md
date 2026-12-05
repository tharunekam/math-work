# Exact cluster set for independent logarithmic sampling

Let events n∈A be independent, with p_n ∼ κ√(log n/n), κ>0. Put c=πκ² and I(x)=(x log(x/c)−x+c)/2, I(0)=c/2. Almost surely the subsequential limits of the ordered r_A(n)/log n form exactly {x≥0:I(x)≤1}. Thus limsup is the unique root I(x)=1 above c. The liminf is zero if c≤2 and the smaller positive root otherwise.

Count unordered pairs once. Let W_n count those with n^(3/4)≤a<n/2 and b=n−a. The omitted pairs with a<n^(3/4), a<n/2, have independent indicators within the row, and their mean is O(n^(−1/8)log n) by p_a≤C√(log(a+2)/(a+1)). Their probability of numbering at least ten is bounded by the tenth power of this mean divided by 10!, by the expected count of ten-element subsets. This is summable in n. The diagonal costs at most one, hence r_A(n)=2W_n+O(1) eventually almost surely. Write λ_n=E W_n. For fixed δ∈(0,1/2), the sum over δn≤a<n/2 divided by log n tends to κ²∫_[δ,1/2](u(1−u))^(−1/2)du. The contribution from a<δn is O(√δ log n), so λ_n∼(c/2)log n.

For distinct n,m in [N,2N], union the trimmed unordered pair edges of their rows. Each row is a matching. No cycle is possible since two successive alternating edge reflections compose to translation by m−n. The graph is a forest of paths, with O(N) edges and vertex probabilities bounded by P=O(N^(−3/8)√log N).

To estimate E[z^W_n w^W_m] on a fixed complex bidisk, assign each edge u_e=z−1 or w−1. On each path let Z_i be the expectation of the product of factors 1+u_e X_a X_b through vertex i, with X_a the Bernoulli indicator. Let Q_i be the expectation of X_i times that product divided by Z_i. Initially Z_1=1,Q_1=p_1. Recursively
    Z_(i+1)/Z_i=1+u_e p_(i+1)Q_i,
    Q_(i+1)=p_(i+1)(1+u_e Q_i)/(1+u_e p_(i+1)Q_i).
Induction first gives |Q_i|≤2p_i for large N, then Q_i=p_i(1+O(P)). Denominators stay nonzero, and the logarithm of each ratio is u_e p_i p_(i+1)+O(P³). Independence across paths yields
    E[z^W_n w^W_m]=exp(λ_n(z−1)+λ_m(w−1))(1+O(Δ)),
uniformly, Δ=N^(−1/8)(log N)^(3/2). Setting w=1 gives the marginal estimate.

Fix x>0, k_j=⌈x log j/2⌉ and q_j=e^(−λ_j) λ_j^k_j/k_j!. Cauchy's coefficient bound on radii k_j/λ_j (uniformly bounded) bounds the absolute error in the joint single-mass probability by O(Δ) times the product, for j=n,m, of exp(k_j−λ_j)(λ_j/k_j)^k_j. Each factor is O(√k_j) q_j by Stirling. The joint probability is therefore q_n q_m(1+O(Δ log N)); the marginal is q_n(1+O(Δ√log N)).

Stirling gives q_n=n^(−I(x)+o(1)). If I(x)<β<1, the count T of exact hits W_n=k_n in the shell has ET≥N^(1−β) for large N. The preceding bounds give Var T≤ET+O(Δ log N)(ET)². Chebyshev bounds P(T=0) by N^(−1+β)+O(Δ log N), summable over dyadic N. Thus every large shell attains the specified single mass almost surely. A countable dense set of x>0 with I(x)<1 gives the entire closed interval as subsequential limits.

Conversely, for I(x)>1 the appropriate one-row upper tail (x>c) or lower tail (0<x<c) at x log n/2 has probability ≤n^(−I(x)+o(1)), by the independent Bernoulli moment bound with exponent log(x/c). Summability, rational thresholds and the uniform O(1) trimming bound exclude limits outside this interval. This proof concerns typical independent sampling; it does not exclude a deterministic or correlated witness.

Scope of verification: this is a written probabilistic argument. Its infinite-limit assertions have not been checked in Lean. The model is the classical independent logarithmic sampling construction described by Erdős. See [An explicit economical additive basis](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/an-explicit-economical-additive-basis/F749896F8A541F7CF51238D198C9B064) for background. No priority claim is made for the cluster-set calculation.
