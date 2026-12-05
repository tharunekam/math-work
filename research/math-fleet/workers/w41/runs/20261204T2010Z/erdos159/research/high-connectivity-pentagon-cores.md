# Finding highly connected subgraphs with many pentagons on every edge

Let F be a nonempty finite simple four-cycle-free graph of maximum degree Δ. Write P(X) for the number of unoriented simple five-cycles in a graph X. The internal load of an edge of X is its number of five-cycles entirely in X. Suppose every edge of F has load at least L. For every integer k≥1 with L≥128kΔ, some k-vertex-connected edge subgraph H has minimum internal edge load at least L/8. In particular, the vertex connectivity can have order L/Δ with an absolute coefficient. The graph on the same vertices induced in an ambient graph containing F retains that connectivity and retains H as a spanning internally supported subgraph. Additional ambient edges need not satisfy the load bound.

## Counting cycles across a cut

A pentagon in a C₄-free graph is induced, because a chord forms a four-cycle. Two nonadjacent vertices x,y lie together on at most Δ pentagons. In any such pentagon they have distance two and hence a unique common neighbor. The complementary three-edge path uses one edge between N(x) and N(y), with both intermediaries different from the common neighbor. These edges form a matching by the common-neighbor bound. There are at most min(d(x),d(y)) choices.

Let removal of S split vertices into two nonempty parts A,B with no A–B edge. A pentagon visiting both parts contains two nonadjacent S-vertices. Removing zero vertices, one vertex or a pair of adjacent vertices from a pentagon leaves its other vertices connected. Any three of its vertices contain a nonadjacent pair. Charging each crossing pentagon to one such pair gives at most |S|²Δ/2 crossings. With X₁ and X₂ induced on A∪S and B∪S respectively, P(X)≤P(X₁)+P(X₂)+|S|²Δ/2.

## Density preserved under edge and vertex deletion

Set D=L/8 and first take λ=D. More generally the same algorithm works for any 16kΔ≤λ≤D. Starting from F, maintain an edge subgraph X with m edges such that

    m ≥ 2k²,       P(X) > D(m−k²).

F qualifies since P(F)≥Lm/5 and every incident vertex has degree ≥1+L/Δ. The latter follows by bounding the load at xy by (d(x)−1)(d(y)−1), because distinct opposites use distinct pairs of intermediaries. In particular Δ≥k. Remove isolated vertices. The edge count cannot equal 2k² while the strict inequality holds. Every edge has at most 2m opposite vertices, so P(X)≤2m²/5; when m=2k² this is below Dm/2 because D≥16kΔ≥16k².

Delete edges of load ≤λ one by one. Each deletion preserves both inequalities. When no such edge remains, the same product bound gives minimum degree δ>λ/Δ≥16k. If X has a separating set S of size <k (including an empty set for disconnected X), write A,B as above. Each outer part contains at least δ−k vertices, by considering the degree of one of its vertices. Each side with S restored contains at least (δ−k)δ/2>2k² edges, and fewer than m. If neither side satisfies the strict density inequality, writing m_i for its edge count gives

    P(X) ≤ D(m₁+m₂−2k²)+k²Δ/2
         ≤ D(m+ k²/2−2k²)+k²Δ/2 ≤ D(m−k²),

since the shared edges have both endpoints in S and D≥Δ. This is a contradiction. Retain a side satisfying the invariant, then repeat. The edge count strictly decreases at every step. The final subgraph is k-connected, has all edge loads >λ, and has average edge load 5P(H)/m>5D/2. In particular |V(H)|>5D/2 since different pentagons on an edge have distinct opposite vertices. No logarithmic factor is lost. The final H need only be an edge subgraph.

The argument also works when the two displayed initial inequalities hold directly for F, provided Δ≥k and D≥λ≥16kΔ. Restricting to an induced side only discards vertices outside that side and their incident edges. Consequently, if S₀ is any independent set of the *final* H, every original F-edge with both endpoints in S₀ disappeared during a weak-edge deletion. In any edge subgraph of F[S₀], its first deleted edge therefore has load at most λ. This retains the independence restriction from internally-supported-pentagon-edges.md.

## Simultaneous chromatic strength in a hypothetical counterexample

Consider an ambient C₄-free graph of order n=a²/b and independence number a, along a near-quadratic sequence where b→∞ and b=a^o(1). The earlier trimming argument gives an induced starting graph F on at least n/4 vertices of maximum degree Δ≤3√n and minimum degree d≥floor(n/(4a)). Its pentagon count satisfies P(F)≥|E(F)|d³/(40a) for large a. Take D=d³/(80a), which is at least a constant times a²/b³. For any fixed real r>0 take λ=a²/b^(3(r+3)), and k=floor(λ/(16Δ)). These parameters have D≥λ≥16kΔ eventually, k=a^(1−o(1)), and the starting edge count exceeds 2k² (for instance Δ≥d and λ≪d²).

The retained order is at least 5D/2. For any independent S₀ of H, the ambient induced graph F[S₀] has independence ≤a and its largest minimum edge load over subgraphs is ≤λ, by the deletion order. The earlier edge-load order theorem gives |S₀|≤a(3+max(2√a,(10aλ)^(1/3)))=O(a²/b^(r+3)). Thus H itself has chromatic number at least a constant times b^r, k-vertex-connectivity of order a^(1−o(1)), and at least a^(2−o(1)) internal pentagons on every edge simultaneously. Only the ambient induced graph on V(H) is known to have independence ≤a. This is a necessary structural property of hypothetical near-quadratic graphs. An unrestricted fixed power saving still remains to be proved.

## Independent finite checks

Run `node pentagon_separator_check.js` to reproduce `pentagon_separator_results.json`. It enumerates all 8,598 labelled C₄-free graphs through six vertices, checks 81,503 nonadjacent vertex pairs and every one of 526,863 separator bipartitions, including 18,840 with actual crossing pentagons.

For a nonvacuous example of the k=2 threshold, take the simple orthogonality graph of the projective plane over the field with q=521 elements, then glue two copies at one vertex. Two distinct projective points have only one possible common neighbor. At adjacent u,v the opposite vertices are exactly the points outside the three polar lines belonging to u,v and u×v. Indeed the two intermediaries at x are u×x and v×x. They are distinct when x lies outside the third line, and being outside the first two makes them legitimate distinct vertices of the cycle. Any opposite necessarily meets these conditions by inducedness and uniqueness. Thus every edge has at least q²−2q−2=270397 pentagons. The glued graph has maximum degree at most 1044 and 543925 vertices, exceeding the required load 128·2·1044=267264. It has a genuine one-vertex separation. Each original copy survives that separation intact. For example each copy stays connected after deleting one vertex s: between remaining x and y, route via a point z outside the polar lines of x,y,s and outside {x,y,s}; each needed two-step connection to z avoids s. The checker evaluates every projective point for two explicit edges at q=521, and obtains exact loads 270400 and 270920. The all-edge lower bound comes from the three-line argument. These checks and hand proofs have no Lean acceptance claim.
