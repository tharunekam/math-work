# Rank one suffices for the full original signed even tail

Let n>2 be even. Use the original signed modular sphere sizes g_j, the projective Cayley graph Q, its spheres L_j, and tails U_j=⋃_(i≥j)L_i. Fill all complete native hexagons in each induced tail component. If every component of U_d has first mod-two homology rank at most one, then

    g_(j+1) ≤ g_j  for every j≥max(d,3).

This removes the rank-zero assumption from the W03 signed terminal criterion. By the independent-cycle bound it suffices for all components to have fewer than ⌈3σ_n/2⌉−1 vertices, where σ_n is the shortest nontrivial integral projective congruence relation. In particular a signed even rebound at any j≥3 requires one component of U_j with two independent surviving cycles and at least that many vertices. No exceptional cutoff comparison remains. This is a mathematical proof for the registered signed group; it does not show that sufficiently large intermediate tails always have rank at most one.

## What a flat projective step of rank one forces

All subsequent tail ranks remain at most one by the W03 homology-injection argument. At any fixed j≥max(d,3) each component C contributes Δ_C=|C∩L_(j+1)|−|C∩L_j|≤0. If the total step is flat, each such contribution is zero. Consider a nonempty component of this kind.

A faceless component cannot contribute zero. A singleton contributes −1. In any other faceless component equality in the degree formula Δ_C=2τ−2−b₂−|C∩U_(j+2)| requires τ=1, b₂=0, and no vertex above j+1. Bipartiteness and the requirement that every layer-j vertex have within-C degree at most one then make a cycle impossible. This contradicts τ=1.

Let F>0 be the number of complete faces. In the face-union inequality 0=Δ_C≤2τ+β_A−k−2 with β_A≤τ≤1 and k≥1, equality forces τ=β_A=k=1. Thus its face adjacency graph is connected and unicyclic, with F shared rotation pairs and F unshared rotation pairs. A shared pair is a rotation edge belonging to two complete faces. Both of its endpoints have within-C degree three: the two faces supply both translation edges and the rotation edge there. Neither endpoint can therefore lie in L_j.

Equality also forces exactness of the covered-pair count. The set of charged vertices is the disjoint union of the within-C degree-two vertices of L_j and all vertices of U_(j+2)∩C. It has exactly one member in each covered rotation pair and no members outside these pairs. Consequently each covered pair has one middle endpoint at depth j+1; its other endpoint is at j or j+2, since the graph is bipartite and that edge changes depth by exactly one. On every shared pair the other endpoint must be at j+2.

Each of the F middle endpoints of shared pairs needs a predecessor of depth j. It must be a translation neighbor, and both its translation edges belong to complete faces. Hence its predecessor is on an unshared covered pair. Each of the F unshared pairs can supply at most one such predecessor: it has at most one depth-j endpoint and only one translation edge at that endpoint lies in its unique complete face. Counting obligations proves all of the following simultaneously.

1. Every unshared pair has a low endpoint at depth j and a middle endpoint at j+1.
2. The unique in-face translation neighbor of each such low endpoint is a shared middle endpoint.
3. Every shared middle endpoint has exactly one predecessor, namely its assigned low neighbor. Its other translation neighbor and its rotation partner both lie at j+2.

There are no other layer-j vertices with a rotation neighbor at j+1. To see this, inspect how the connected component can leave its union of faces. Only unshared rotation pairs have any uncovered incident edge, and such edges are translation edges. A low endpoint has two face neighbors, and its remaining neighbor has to be its predecessor at j−1. A middle endpoint's third neighbor, if outside the face union, is shallow: any neighbor above j+1 would be charged and every charged vertex is already covered. This outside neighbor has depth j and within-C degree one, since outside degree-two shallow vertices would also be charged. Thus all vertices outside the face union are leaves attached by translation edges. They have no outward rotation.

## Why a positive sign correction contradicts this local structure

For even n the W03 signed cutoff has its common last positive delay B. If B<m=⌊n/2⌋, the only positive increment in the correction to 2|L_j| at j≥3 occurs at j=B. If B=m the positive increments occur at j=m−1 and j=m. At any other j a weak projective descent gives a weak signed one. If the projective step is strict then a drop of at least one absorbs every positive correction, whose increment is at most two. It remains to exclude a flat projective step at these specified j.

In the ordinary case put j=B. The element x=t^j has only pure translation geodesics. Its rotation neighbor xs lies at j+1, since its sign delay is two and |−T^j|=1+|s t^j|; inversion and the marking reflection give the same length for t^j s. If this component contributed zero, x would have to be an unshared low endpoint. Its in-face translation neighbor is consequently shared middle and has x as its unique predecessor. That neighbor must be t^(j+1), because t^(j−1) is a predecessor of x at j−1. All shortest words for t^(j+1) would then be pure translations, by appending the forward translation to a shortest word for x. This contradicts the defining delay-zero condition at j+1: that condition guarantees a projective geodesic containing a rotation.

If B=m and j=m−1, the same reasoning makes t^m a shared middle endpoint with a unique predecessor. But the two distinct elements t^(m−1) and t^(−(m−1)) are both its genuine predecessors by positive delay through m. Finally, if j=m, the antipodal pure element t^m again has an outward rotation and would have to be an unshared low endpoint. Its two translation neighbors both already have distance m−1, contrary to the required in-face translation neighbor at j+1.

This excludes all possible positive sign corrections at a flat step. The final signed statement follows, including any layers above the projective diameter by the sign polynomial (or directly by the final-step argument in terminal-four-layer-contraction.md). For a flat rank-one component the count actually gives F points at j+2, 2F at j+1, and 2F at j: each unshared middle endpoint has its remaining translation neighbor as a distinct exterior shallow leaf. The obstruction at the sign cutoff uses the unique-predecessor property rather than the size identity.
