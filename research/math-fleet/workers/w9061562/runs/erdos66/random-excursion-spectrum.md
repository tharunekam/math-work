# Exact pointwise excursions of the independent model

Fix c>0. For the independent A in [the interval proof](local-window-energy.md), the almost sure set of subsequential limits of r_A(n)/log(n+1) is

    { c u : u≥0 and I_c(u)≤1 },  I_c(u)=(c/2)(u log u−u+1),               (1)

with 0 log 0=0. Thus this specific witness can have uniform mean-square convergence on all long arithmetic progressions and still has both upward and downward relative excursions. Erdős already observed almost-sure failure of the pointwise asymptotic for this model in [Problems and results in additive number theory, 1956, pp. 130–131, (7)](https://combinatorica.hu/~p_erdos/1956-17.pdf). The proof below computes the excursion spectrum, with no claim of priority.

## Truncation without a significant pointwise change

On each dyadic scale N use J=ceil(N^(1/10)). For N≤n<2N let W_n count unordered distinct pairs i+j=n with i,j≥J and both selected. Almost surely eventually, simultaneously over each dyadic range, |r_A(n)−2W_n|≤5. Indeed every interval of length J+2 in [N/2,3N] eventually has at most two selected elements by a triple union bound O_c(N J² (log N/N)^(3/2)), summable on dyadic scales. Each deleted low pair uses a high partner in [n−J,n], and a diagonal costs at most one. In expectation low pairs cost only O_c(J sqrt(log N/N)). The mean λ_n=E W_n thus satisfies λ_n=(c/2)log N+O_c(1) uniformly in n by the bounded-error convolution estimate in the interval note. For all vertices used, p_i≤P=O_c(N^(-1/20) sqrt(log N)).

## Joint generating functions on paths

For n≠m in the dyadic range form the simple graph with one edge for each eligible pair summing to n or m, coloured by its target. Each colour is a matching. Their union is a disjoint union of paths and isolated vertices. A cycle would alternate colours, and two successive reflections i↦n−i followed by j↦m−j translate a vertex by the nonzero integer m−n. Repetition cannot return it to itself. This remains true after deleting any prescribed edges.

For complex z,w in any fixed bounded polydisk put t_e=z−1 or w−1 according to colour. The joint probability generating function is G=E ∏(1+t_e X_i X_j); distinct paths factor. Along a path write p_0,...,p_s for its vertex probabilities, G_k for its first k-edge factor, and v_k for the tilted expectation of X_k, namely E[X_k ∏_{e≤k}(1+t_e X_iX_j)]/G_k. Directly exposing the next vertex gives

    v_0=p_0,   G_k/G_{k−1}=1+t_k p_k v_{k−1},
    v_k=p_k(1+t_k v_{k−1})/(1+t_k p_k v_{k−1}).

Uniformly for |t_k|≤C and large N, induction gives |v_k|≤2p_k and |v_k−p_k|≤O_C(P p_k). Indeed the denominator has modulus at least 1−2C P², and the second difference equals p_k t_k(1−p_k)v_{k−1} divided by this denominator. Consequently the convergent logarithm series around 1 gives each increment t_k p_k p_{k−1}+O_C(P p_k p_{k−1}). Summing on all paths and exponentiating yields

    G(z,w)=exp(λ_n(z−1)+λ_m(w−1))(1+O_c,C(P log N)).                     (2)

For a deleted-edge graph use its own means in this formula. Deleting a fixed number of edges changes each mean by O(1) uniformly. Formula (2) also holds in one variable for a single matching.

## Relative estimates and counting rare sums

Set k=floor((cu/2)log N) for fixed u>0. Write π_λ(k)=exp(−λ)λ^k/k!. Cauchy coefficient extraction on the circle of radius k/λ_n, and on both such circles for the joint mass, gives

    Pr(W_n=k) = π_{λ_n}(k)(1+O_{c,u}(P log² N)),
    Pr(W_n=k,W_m=k) = π_{λ_n}(k)π_{λ_m}(k)(1+O_{c,u}(P log² N)).

Indeed the absolute error integrand after the contour-radius factors is at most O(P log N) times exp(λ(R−1)) R^(−k) in each coordinate, taking the O(P log N) factor only once. The ratio of this last expression to π_λ(k) equals exp(k)k!/k^k=O(sqrt(k)) by Stirling. The two saddle radii lie in a fixed bounded interval. This argument applies to bounded integer shifts of k and bounded deletions of edges. Since λ_n=(c/2)log N+O_c(1), Stirling also gives π_{λ_n}(k) comparable above and below to

    h_N=N^(−I_c(u))/sqrt(log N),

uniformly in n, with constants depending on c,u. The bounded errors in λ and in the floor only change the multiplicative constants.

Let Y count the targets with W_n=k. Then E Y is comparable to Nh_N, and the joint estimate implies Var(Y)/(E Y)² ≤ 1/E Y+O_{c,u}(P log² N). If I_c(u)<1 these two error bounds are summable over dyadic N. Chebyshev and Borel–Cantelli show Y/(E Y)→1 a.s.; in particular every sufficiently late dyadic range contains order Nh_N such sums. Intersect over a countable dense family of u in the interior. The pointwise truncation estimate then includes all those cu among the subsequential limits.

For any upper threshold u>1 or lower threshold 0<u<1 with I_c(u)>1, apply Markov to u^(W_n) (reversing the threshold for 0<u<1). The matching generating function is at most exp((u−1)λ_n) for u>0, giving probability O_{c,u}(N^(−I_c(u))) per target for crossing (cu/2)log N, up to integer rounding. A union bound over N targets is summable on dyadic scales. Take countably many thresholds dense in the complement to exclude limits there, and take a large upper threshold to see boundedness. Closure supplies the boundary points, including zero when c≤2. When c>2 a small positive lower threshold already excludes zero. This proves (1).

All these assertions concern the independent witness; the exceptional subsets may depend on the realization. A deterministic edit obstruction is recorded in [random-edit-resistance.md](random-edit-resistance.md).
