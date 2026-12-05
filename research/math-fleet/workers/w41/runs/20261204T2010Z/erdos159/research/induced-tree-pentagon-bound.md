# Opposite vertices inducing a fixed tree

Let G have no triangle or four-cycle, and let a be its independence number. For each edge uv, let O be the set of vertices opposite uv on a pentagon. Each x in O has unique left and right labels l(x) and r(x), adjacent to u and v respectively. Every x lies outside both closed endpoint neighborhoods. In particular α(G[O]) ≤ a−1.

Fix any tree T on h ≥ 2 vertices. Define the graph T* by retaining T, adding an edge uv and, for each vertex x of T, adding two fresh vertices and the two paths u–l(x)–x and v–r(x)–x. In a graph G as above with no induced T*, every opposite set O induces a graph of degeneracy less than 3(h−1).

To prove the claim, suppose some nonempty subset U of O induces minimum degree at least 3(h−1). Order the vertices of T so that each after the first has exactly one earlier neighbor. Begin with any vertex of U. Maintain s already embedded vertices inducing the desired subtree with pairwise distinct left labels and pairwise distinct right labels. To attach a vertex to a parent y, seek a neighbor z of y inside U. For each previously embedded vertex w distinct from y, at most one candidate z is adjacent to w since y and w have at most one common neighbor. For each of the s used left labels, at most one candidate z has that label, again by the common-neighbor bound for y and that label. The same holds for the s right labels. These exclusions, at most 3s−1 vertices in total, already remove any selected vertex which is a candidate. Since s ≤ h−1, a candidate remains. Induction embeds the induced, label-distinct copy.

The two endpoints, these 2h labels and the embedded tree induce T*. The left labels form an independent set in N(u), and the right labels likewise. Any edge between left and right labels would form a four-cycle with u and v. Adjacency of an opposite vertex to a label of a different embedded vertex is ruled out by uniqueness of its own labels. This proves the degeneracy claim.

Greedy coloring now gives |O| ≤ 3(h−1)(a−1) in G and in every induced subgraph (apply the claim inside that induced subgraph). In an induced subgraph of minimum degree d ≥ 2 and independence A, the edge load inequality gives

    d(d−1)² ≤ (A−1) [d−1 + max_e |O(e)|].

Here d ≤ A by triangle-freeness. With K=3(h−1), the right side is at most (K+1)(a−1)². Applied to a subgraph realizing the degeneracy D, this yields D−1 ≤ (K+1)^(1/3)(a−1)^(2/3) if D≥2. The greedy coloring of G gives

    |V(G)| ≤ a [2 + (3h−2)^(1/3)(a−1)^(2/3)]

for every nonempty G in the stated class, also when D≤1. Hence every fixed tree template gives a 5/3 exponent. This argument supplies no bound on the size of the largest induced tree in an unrestricted opposite set. The separate pentagon_global_incidence.md gives the stronger constant for stars.
