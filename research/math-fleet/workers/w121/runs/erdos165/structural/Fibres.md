# Using the independence cap to force regularity of template fibres

Let G be triangle-free and let α be its independence number. For two nonadjacent vertices u,v, write c=|N(u)∩N(v)| and let λ be the maximum number of internally vertex-disjoint paths of length three between u and v. There is an exact identity

    α(G[N(u)∪N(v)]) = d(u)+d(v)−c−λ.

The graph induced by the exclusive neighborhoods is bipartite, since each neighborhood is independent. The common neighbors are isolated in the induced union. Its matching number equals λ by the path–matching correspondence in Conditioning.md. König's bipartite matching theorem identifies matching number with minimum vertex cover, proving the identity. In particular λ≥d(u)+d(v)−c−α.

In fact all fibre sizes can be treated by the same neighborhood budget. Let U=V(G)∖D admit a homomorphism to a triangle-free graph. Choose disjoint nonempty blocks F₁,…,Fₚ of surviving vertices, each block lying inside a single fibre. Write N(F) for the union of neighborhoods in G of members of F. Then

    ∑ᵢ (|N(Fᵢ)|−α)₊ ≤ e(D,U).

The surviving vertices in N(Fᵢ) map into the neighborhood of a single vertex in the target and therefore form an independent set. Any excess over α is made up of deleted vertices adjacent to Fᵢ. A given deleted vertex can be charged by at most as many blocks as it has neighbors in U, because the blocks are disjoint. Summation proves the bound. The same argument applies even if the original graph has triangles outside U.

For a regular or nearly regular Ramsey graph with α<k, minimum degree at least (τ−o(1))k and maximum pair codegree o(k), fix a positive integer r such that rτ>1. Every r-vertex block has at least (rτ−o(1))k neighbors by the first two inclusion–exclusion terms. Thus a family of such fibre blocks has at most Δ|D|/((rτ−1−o(1))k)=O(|D|) members, since Δ≤k−1. Pack disjoint r-blocks within each fibre. Every fibre has at most r−1 vertices outside the packed blocks, hence every triangle-free image has

    m ≥ (N−O(|D|))/(r−1)     (r≥2).

For τ>1/2, even after deleting o(N) vertices one cannot merge a positive proportion of the graph into fewer image vertices. For τ=1/2, all but o(N) vertices of any resulting fibres can be placed in groups of size at most two, so m≥N/2−o(N). More precisely, the total number of vertices in fibres of size at least r is O(|D|), since a fibre of size q≥r has q≤(2r−1)floor(q/r). These statements require the minimum degree and codegree assumptions. Ramsey graphs can have large codegrees, including genuine twins.

The 1991 Shearer bound gives d≥(c−o(1))k for near-regular Ramsey graphs of order (c+o(1))k²/log k, using its degree-d asymptotic log(d)/d. Thus a regular, low-codegree family beating coefficient 1/2 must survive all o(N)-vertex deletions with N−o(N) distinct images under every triangle-free homomorphism. The estimates also quantify the alternative: if linear compression occurs, a linear disjoint collection of same-fibre pairs must have union of neighborhoods of size at most k+o(k) on average. For degrees (τ−o(1))k with τ>1/2 this forces total common-neighborhood mass at least (2τ−1−o(1))k times the number of pairs.
