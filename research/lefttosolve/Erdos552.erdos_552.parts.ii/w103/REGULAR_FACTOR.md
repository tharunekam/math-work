# A spanning regular factor at loss at most two

**Theorem.** Fix C≥0. For every sufficiently large N depending on C, let G be a simple four-cycle-free graph of order N and minimum degree d≥√N−C. For any positive k<d with kN even and d−k bounded independently of N, G contains a spanning k-regular graph. The threshold can depend on the upper bound for d−k. In particular k=d−1 is available whenever (d−1)N is even. The largest even k<d is always available and satisfies k≥d−2. Each of these spanning subgraphs is four-cycle-free.

## Neighborhood and cut estimates

Let Δ be the maximum degree. Every pair of distinct vertices has at most one common neighbor. At a vertex v, the sets Γ(u) minus v, indexed by neighbors u of v, are disjoint. Counting gives Δ(d−1)≤N−1. Combined with N≤(d+C)² this yields N/d²→1 and Δ≤d+D for a constant D depending only on C.

Write Γ(X) for the union of the open neighborhoods of the vertices of X, which may overlap X. For nonempty X of size x, let u_y count the neighbors of y in X, and put L=Σu_y≥dx. Since Σu_y(u_y−1)≤x(x−1), Cauchy–Schwarz gives

    |Γ(X)| ≥ L²/[L+x(x−1)] ≥ d²x/(d+x−1).                       (1)

The last step uses monotonicity in L. For any fixed α>0, (1) gives |Γ(X)|≥(1−o_C(1))N uniformly for x≥αN.

**Toughness bound.** If deleting a set W of size h leaves q≥2 components, then h/q=Ω_C(√d). To see this, first let I be independent, of size x≥1. Since Γ(I) is disjoint from I, (1) gives

    x² ≤ (N−d+1−d²)x + N(d−1).

The coefficient of x is O_C(d), and N=O_C(d²), so the quadratic formula bounds the independence number by O_C(d^{3/2}). When h≥N/8, choosing one representative from each component gives an independent set of size q, hence h/q=Ω_C(√d).

For 0≤h<N/8, no union X of surviving components can have N/4≤x≤N/2. Its neighborhood is contained in W∪X of size at most 5N/8, contradicting (1) for large d. More than 7N/8 vertices survive. If there were no component larger than N/2, either one component would belong to the forbidden interval or components smaller than N/4 could be accumulated until their total first reached N/4, again in that interval. Thus one component exceeds N/2. The union X of all others has size x<N/4. If q≥2 then x≥1. Combining (1) with |Γ(X)|≤h+x gives

    [d²−h−x−d+1] x ≤ (d−1)h.

The bracket exceeds d²/2 for all sufficiently large d, since h+x<3N/8 and N/d²→1. We get x≤2h/d, h≥d/2 and q≤1+x≤4h/d. This proves the toughness bound. The h=0 case of the same argument also proves connectivity.

**Edges between two sets.** For disjoint S,T of sizes s,t with e edges between them,

    e² ≤ s[e+t(t−1)],              e ≤ s+t√s.                  (2)

Indeed, sum the squared numbers of neighbors in T over vertices of S. Their off-diagonal contributions count ordered pairs in T at most once. Cauchy–Schwarz gives the first inequality, and solving the quadratic or substituting s+t√s gives the second. The bounds also hold when s=0.

## The prescribed deletion degrees

Put f(v)=deg(v)−k and fix an integer b≥D+d−k, so that 1≤f(v)≤b and Σf is even. By Tutte's f-factor theorem, an f-factor exists if for every pair of disjoint sets S,T,

    f(S) + Σ_{v∈T} deg_{G−S}(v) − f(T) − q(S,T) ≥ 0,           (3)

where q(S,T) counts the components U of G−(S∪T) for which f(U)+e(U,T) is odd and f(X) denotes the sum of f over X.

Set h=s+t. For h=0, (3) holds by connectivity and parity. For h=1, q(S,T)≤1 by the toughness bound. If s=1, use f(S)≥1. If t=1, use deg(v)−f(v)=k≥1. For h≥2 we have q(S,T)≤h/2: this is immediate if at most one component survives, and otherwise follows from the growing toughness bound.

If s≥(2b+1)t, the left side of (3) is at least s−bt−(s+t)/2≥0. Otherwise t>0 and s<(2b+1)t. Since s+t≤N, we have s≤ρ²N with ρ=√[(2b+1)/(2b+2)]<1. Equation (2) now gives

    Σ_{v∈T} deg_{G−S}(v) ≥ dt−e
       ≥ [d−(2b+1)−ρ(d+C)]t.

For fixed C,b the bracket tends to infinity with d. For sufficiently large d it exceeds 2b+1, which covers f(T)≤bt and q(S,T)≤(s+t)/2≤(b+1)t. Thus (3) holds. Removing an f-factor gives the required spanning k-regular subgraph.

## Classical prescribed-factor theorem as a second proof

The cut bound also allows a direct application of Katerinis's prescribed-factor theorem. For fixed positive integers a≤b, toughness at least [(a+b)²+2(b−a)+1]/(4a) suffices for any integer demands a≤f(v)≤b of even total at the large orders considered here. The stated threshold covers both parity cases. Set a=1 and use the demands above. [Katerinis, Discrete Mathematics 80 (1990), 81–92](https://www.sciencedirect.com/science/article/pii/0012365X9090297U) · [Theorem 3.2.2, p. 90](https://oss0-cdn.changxianggu.com/book/chapter/269_9787040257588.pdf)

## Consequence for Erdős 552(ii)

The existing W18 bridge identifies the root's negation with the existence, at every sufficiently large order N, of a C₄-free graph of minimum degree at least floor(√N)−c for one fixed c. Applying the theorem gives a spanning even-regular witness at every such order, with loss at most two more degrees. Conversely, regular witnesses with that bounded loss satisfy the minimum-degree condition. This leaves the existence of the all-orders family open. It makes no assertion about which graph maximizes edge count or whether its precise minimum degree can be retained.

This is a paper deduction. The counting identity and the minimum-degree version of the bridge are previous W18 results. The argument uses the classical f-factor theorem and has not been compiled in Lean. The independent factor claim here preserves the order and tolerates losing at most two degrees.
