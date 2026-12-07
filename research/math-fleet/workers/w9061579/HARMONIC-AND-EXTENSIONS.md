# A convergent reciprocal sum and the count of even-width extensions

Let I be the set of **positive indices** n for which D(T(n)) is triangular. For q=10^s, let G(q) count ordered pairs (T(n),B) with n∈I and B any triangular width-2s decimal extension of T(n). Let E(q) count the same pairs with B also in A087597. All counts are over the full positive integers.

The [square sieve](GLOBAL-INDEX-BOUND.md) gives some c>0 with I(x)=#{n∈I:n≤x}≪x exp(−c√log x). Partial summation, or a decomposition into multiplicative intervals, gives

    Σ_{n∈I, n>y} 1/n ≪ (1+√log y) exp(−c√log y).

In particular the reciprocal series over positive qualifying indices converges. The equivalent weighted series over positive values, Σ_{A∈S}1/√A, converges as well.

**Theorem.** For some c₁,c₂>0,

    G(q) = Lq + O(q exp(−c₁√log q)),
    E(q) ≪ q exp(−c₂(log q)^(1/4)),

where

    L=Σ_{n∈I} [√(n(n+1)+2)−√(n(n+1))].

The [147 archived witnesses](even-widths/w125-index-pairs.json), with the zero index omitted, certify L≥2.545587296210634272. This is a one-sided bound: exhaustion of the sequence beyond the finite list is unnecessary. The factor on G(q) describes triangular child candidates with a genuine sequence parent. The smaller bound E(q) additionally tests the child's difference.

**Proof.** The count g_q(n) of triangular children from T(n) is the number of integer m in the interval specified by q²T(n)≤T(m)<q²(T(n)+1). Solving the quadratic inequalities gives

    g_q(n)=q[√(n(n+1)+2)−√(n(n+1))]+O(1)

with an absolute error for every n≥1. This follows either by interval endpoints or by using (√(8x+1)−1)/2=√(2x)−1/2+O(1/√x) at the two endpoints. The [exact even-width criterion](PREFIX_RESULTS.md) permits a child only when 4n+2<7q. The summand defining L equals 2/(√(n(n+1)+2)+√(n(n+1))) and is bounded by 1/n. Truncating at 4n+2<7q thus costs O(q exp(−c₁√log q)) by the reciprocal tail bound, after decreasing c₁. The sum of the O(1) rounding errors is bounded by I(2q). This proves the asymptotic.

For E(q), split at n=Y=exp(κ√log q) for a sufficiently small fixed κ>0. For n≤Y every child has index m≤Cq(Y+1). Summing the full-sequence estimate up to this common bound over at most Y parents costs O(q(Y+1)² exp(−c√log q)). Choose κ<c/4. For n>Y bound by all triangular children, using g_q(n)≪q/n+1 and the cutoff n<2q. The total is O(q Σ_{n∈I,n>Y}1/n + I(2q)), which is O(q exp(−c₂(log q)^(1/4))) after adjusting c₂. This proves both claims.

The [integer calculation](even-widths/weight-lower.js) rounds each square root in the denominator up at scale 10^18 and rounds each summand down at that scale. [Numerical certificate](even-widths/weight-lower.json).