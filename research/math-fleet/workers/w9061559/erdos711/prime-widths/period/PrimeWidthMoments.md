# Mean, variance, and the critical third moment

Use the notation of PrimePeriodMatching.md. Let L=(n log n)^(2/3) and V=(2n−W)/L. If Y has survival probability exp(−t³/24) on t≥0, then for every 0<r≤3,

    E|V|^r → E Y^r = 24^(r/3) Γ(1+r/3),
    E[(−V)_+^r] → 0.

In particular,

    E W = 2n − 24^(1/3) Γ(4/3) L + o(L),
    Var(W) = 24^(2/3) [Γ(5/3) − Γ(4/3)²] L² + o(L²).

The companion large-deviation construction shows divergence of E|V|^r for every r>3. These claims concern second-order normalized fluctuations. At first order W/n tends to 2 in every fixed positive moment.

## A summable bound for ordinary witnesses

Consider only the band y<p≤n in the first 2n positions. There are no loops. A forced edge closing at position x has weight at most w(x)=1/max(y,x/2), because its upper endpoint is at most 2p. A theta can be explored by tracing its first path from its root x to the other branch vertex, then tracing the other two paths back toward x. Both forced steps close at x. For a barbell root at the smaller numerical value of the two attachment sites, naming this value x. Close the first cycle at x, follow the joining path to the other site v, and close the second cycle there. The constraint v≥x gives w(v)≤w(x). For a figure eight both attachment sites equal x. These arguments bound the forced weights jointly by w(x)², even after summing over free paths: the labels are distinct in every genuine witness and the inequality on the two site values is imposed before relaxing restrictions.

The graph of ordinary edges is simple because different labels give different lengths. At most one of the three theta paths has length one, so at least five edges are present, of which at least three are free. An ordinary barbell has at least two cycles of length three and hence at least four free steps. Write s=2∑_{y<p≤n}1/p. For s≤s0<1 the length sums with these restrictions are O_{s0}(s³). Indeed the number of triples with j free steps is O((j+1)²) and j≥3. The prior geometric weight bound and ∑_{x=1}^{2n} w(x)²=O(1/y) yield

    Pr(the ordinary band has no matching using its first two hits) ≪_{s0} s³/y.

The same bound applies with an empty band, when s=0.

## Intervals too short to match

Let integer d satisfy L≤d≤n/2, and H=2n−d. Take all primes in [ceil(n−d/4),n]. The short-interval prime number theorem cited in the main proof gives at least c d/log n such primes uniformly for all sufficiently large n. Each prime has the same set I of at least d/2−O(1) eligible positions in common with every other prime for its singleton. For example take I=[H−p_min+1,p_min] for p_min=ceil(n−d/4). Hits in I are singletons for that row.

The number of rows whose first hit falls in I is a sum of independent indicators with mean μ≳d²/(n log n). A Chernoff bound gives probability at most exp(−μ/8) for fewer than μ/2 such rows. Conditional on the selected row identities, their first hits are independent uniform points of I. For m=floor(μ/2) selected rows the probability of all different points is at most exp(−m(m−1)/(2|I|)), by the birthday bound, with probability zero when m>|I|. Since μ grows uniformly on this range and d≤n/2, we obtain

    Pr(W≤2n−d) ≤ 2 exp(−c d³/[n²(log n)²]).

For d≥n/2 use monotonicity at floor(n/2). The deterministic bound V_+≤2n/L makes the contribution of this remaining range exponentially small even after multiplying by any fixed power of n. Layer-cake integration and the distributional limit give E(V_+^r)→E(Y^r) for every fixed r>0.

## Intervals longer than 2n

Fix ε>0 and choose a large constant C, for instance C=50 (natural logarithms). For integer h between εL and floor(C n log n) let y=floor(h/(C log n)), so y≥1 for all sufficiently large n. Match the large band y<p≤n in the first 2n positions and the remaining primes in the next h. Write A for the event that a position in this latter block belongs to more than b=floor(h/y) of the small rows. Each small row has at least b hits. Counting incidences and applying Hall gives a matching whenever A fails. At each fixed position the exponential moment of its small-prime load is O(log n) at base 2. Markov and a union bound give Pr(A)≪h(log n)2^(−b)≪n^(−20), with this choice of C. No independence across positions or between the two failure events is needed.

Uniformly in this range y≥n^(5/8) for all sufficiently large n depending on ε, so s≤s0<1 by Mertens. We have

    Pr(W>2n+h) ≪ (log n / h) s³ + n^(−20).

For h≥n we also have y≥n/(2C log n). Partial summation from the elementary prime count π(u)≪u/log u on this range yields s≪(1+log log n)/log n. Equivalently, split [y,n] into O(log log n) dyadic intervals, each of reciprocal-prime mass O(1/log n).

Put U=(W−2n)_+. Its contribution to E[(U/L)³] from layer-cake integration over h≤εL is at most ε³. Over εL≤h≤n the integral is O(n² log n/L³)=O(1/log n), using s=O(1). Over n≤h≤C n log n it is

    O((log n)(n log n)² L^(−3) ((1+log log n)/log n)³)
    = O((1+log log n)³/(log n)²).

Changing integer cutoffs by one changes none of the bounds; one can sum 3(h+1)² times the integer tail probabilities instead of integrating. The n^(−20) error is negligible. Above floor(C n log n), apply the same load argument to all primes in one block of that length (b≥C log n−2), then use W≤n² to bound the negligible tail. Let ε decrease to zero to obtain E[(U/L)³]→0. The lower positive absolute powers follow by the power mean inequality. Combining the two one-sided estimates proves the displayed moment statements.

## Criticality

The separate six-row construction, in SharpPrimeMomentObstruction.md, gives Pr(W>floor(9n/4)) ≫ 1/[n(log n)^6]. An overshoot of this size contributes at least a constant times n^(r/3−1)/(log n)^(6+2r/3) to E|V|^r. Thus the endpoint r=3 is included, and every r>3 has divergent absolute moment. None of the moment conclusions requires a worst-case upper bound from the distinct-multiples literature.
