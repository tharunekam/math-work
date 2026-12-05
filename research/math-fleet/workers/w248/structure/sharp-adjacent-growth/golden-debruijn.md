# Exact density of every binary Fibonacci de Bruijn graph

Let V_k be the binary strings of length k with no consecutive ones. An edge of D_k is a legal length-(k+1) string, pointing from its k-letter prefix to its k-letter suffix. Count each loop once, and count the different strings as separate edges. For every k≥1 the entire graph is a densest induced subgraph:

    |E(S)| ≤ r_k |S|,       r_k=F_(k+3)/F_(k+2),       S⊆V_k.

More precisely, every edge has a nonnegative allocation of its unit mass to its two endpoints so that **every** vertex receives exactly r_k. A loop contributes its whole unit to its only vertex. This stronger form gives a full unit of slack for each missing edge whose two endpoints are retained. The formula counts all Fibonacci words and hence is attained by S=V_k.

## An explicit all-order allocation

Write φ=(1+√5)/2, q=1/φ, h(0)=φ, h(1)=1. If an edge appends b to a word v ending in a, put P(v,w)=q h(b)/h(a). This is a Markov transition since the two-symbol adjacency matrix A has Perron vector h and eigenvalue φ. Its transpose T acts on column masses. With i the first symbol of v and l the last, π(v)=h(i)h(l) satisfies Tπ=π by the same eigenvector calculation.

Let b(v)=r_k−deg_in(v), so Σ_v b(v)=0. Define

    f = Σ_(j=0)^(k−1) T^j b  + (T^k b)/(1+q²) + (3/10)π.

For any zero-sum b, T^k b has the form h(l)s(i): a k-step path shifts away the entire initial word, its probability depends on the old and new last symbols, and the remaining compatibility condition depends on the new first symbol alone. Since the sum of h(l) over words starting at i is φ^(k−1)h(i), zero total gives Σ_i h(i)s(i)=0. On this one-dimensional subspace T acts as −q²: on h(l)s(i) its action is h(l)q(As)(i), and the second eigenvalue of the symmetric two-by-two A is −q. Hence f−Tf=b.

Assign the amount f(v)P(v,w) of edge vw to its source and the remainder to its destination. Each vertex gets f(v)+deg_in(v)−(Tf)(v)=r_k. The following bounds prove that both allocated amounts are nonnegative.

## Capacity bounds with an explicit margin

First replace b by b₀(v)=φ−deg_in(v), and in f omit the terminal correction (T^k b)/(1+q²). Let L_j(i) count incoming length-j extensions of a word beginning with i. Then L₀(i)=1, L₁(i)=deg_in(i), and the two-symbol adjacency gives the Fibonacci recurrence, so

    φ L_j(i)−L_(j+1)(i)=(−q)^j b₀(i).

For j<k and a word with symbols v₁,…,v_k, the total of b₀ over the prehistories is the left side. The path probability is q^j h(v_k)/h(v_(k−j)). Consequently the approximate f(v)/h(v_k) equals

    (3/10)h(v₁) + b₀(v₁) S(v),      S(v)=Σ_(j=0)^(k−1) (−q²)^j/h(v_(k−j)).

Since S(empty)=0 and appending a symbol a gives S(new)=1/h(a)−q²S(old), we have 0≤S≤1 for every finite word. For first symbol 0, b₀=−q²; for first symbol 1, b₀=q. Using 8/5<φ and q<5/8 places this approximation strictly between 3/40 and 1−3/40 in both cases.

Set ε=r_k−φ. From F_(m+1)−φ F_m=(−q)^m and F_(k+2)≥φ^k, |ε|≤q^(2k+2). Since 1≤π pointwise and T is a positive operator fixing π, (T^j 1)(v)/h(v_k)≤h(v₁)≤φ at all j. At j=k the last symbol a of the old word must be compatible with v₁. Summing first over its k−1 earlier symbols gives

    (T^k b₀)(v)/h(v_k)=q^k(−q)^(k−1) Σ_(a adjacent to v₁) b₀(a)/h(a).

The final sum is q² for v₁=0 and −q³ for v₁=1. Thus its absolute contribution is ≤q^(2k+1). The total error in the approximation for f(v)/h(v_k), including b−b₀ and the terminal correction, is at most

    kφ q^(2k+2) + [q^(2k+1)+φ q^(2k+2)]/(1+q²) ≤ (k+2)q^(2k+1).

For k≥5 this is at most 7(5/8)^11<3/40; the upper bound decreases thereafter. Hence 0<f(v)/h(v_k)<1. Multiplication by q h(b)≤1 proves 0≤f(v)P(v,w)≤1. For k=1,2,3,4 the explicit rational endpoint allocations in small-allocations.json directly give the same balanced load. This completes the proof for unbounded k.

The independent checker implements the closed formula in the exact field ℚ(√5) with integer coefficient pairs and a common denominator; (1+q²)⁻¹=(3+q)/5. It checks every single edge and vertex through k=17, alongside the four rational initial rows. The all-order conclusion does not extrapolate from these computations.
