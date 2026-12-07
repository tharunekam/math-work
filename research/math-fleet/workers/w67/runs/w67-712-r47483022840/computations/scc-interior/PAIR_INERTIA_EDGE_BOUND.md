# A quantitative edge bound for a selected-pair graph

For every undirected graph on n≥1 vertices, put arbitrary positive real weights on its edges and zero on its diagonal. Let m≥1 be any upper bound on the number of nonpositive eigenvalues of this adjacency matrix F. If b_m(n) is the number of edges of the disjoint union of m balanced cliques on n vertices, then

    |E(G)| ≥ b_m(n) + max(0,n−2m).

Consequently the same lower bound applies on each same-side vertex subset in the generic stationary problem with m its marked-column rank, by MARKED_PAIR_INERTIA.md. The statement concerns the existence of selected same-part pairs. Multiple middles on one pair still give a single graph edge. The positive generic Hessian is used at a perturbed support; the topology and all resulting edge-count conclusions persist at the positive stationary limit.

**Independent sets.** A principal zero block gives a nonpositive subspace of its size. Thus α(G)≤m, and Turán's graph theorem applied to the complement gives b_m(n). The maximum dimension of a nonpositive subspace cannot increase on restriction to a principal submatrix, and this dimension is additive over disjoint components.

**Base line.** Write e=|E(G)|. We show e≥3n−5m by induction on vertex count. Any vertex of degree≥3 can be deleted, with its restricted matrix having at most m nonpositive eigenvalues. If all degrees are at most two it suffices to add the inequalities on paths and cycles using their actual nonpositive counts. An isolated vertex satisfies the inequality. For a path of l≥2 vertices, the bipartition makes the spectrum symmetric, so at least ceil(l/2) eigenvalues are nonpositive, and l−1≥3l−5ceil(l/2). The same bipartition gives at least l/2 nonpositives on each even cycle. Deleting one vertex from an odd cycle of length l≥5 leaves an even-order path, so there are at least (l−1)/2 nonpositives and l≥3l−5(l−1)/2. A positive triangle has two negative eigenvalues by its positive determinant and zero trace. This proves the base.

**Induction on slope.** For every integer d≥3 we prove

    e ≥ dn−[d(d−1)/2+2]m.

The base is d=3. For the next slope, remove vertices of degree at least d+1; proving the next line on the remaining graph suffices upon adding such vertices back. On a graph of maximum degree at most d one has n≤dm. Indeed a d-colorable connected component has an independent set of size at least n_component/d. By Brooks' theorem every component is d-colorable except possibly K_(d+1), since d≥3; components of smaller maximum degree are also immediately d-colorable. A K_(d+1) contains a positive triangle and therefore has at least two nonpositive eigenvalues, enough for n_component≤d times this count. Sum over components. Adding n−dm≤0 to the induction hypothesis yields the next line. The empty remainder also satisfies it. A reference for the coloring fact is the AMS textbook statement of Brooks' theorem, [Theorem 4.11](https://www.ams.org/bookstore/pspdf/amstext-43-prev.pdf).

For n≥2m put a=floor(n/m), d=a+1≥3. The balanced-clique count equals a n−a(a+1)m/2 by expanding the two possible component sizes. The slope-d bound is precisely b_m(n)+n−2m. Together with the independent-set bound this gives the theorem for every n.

**Sharpness.** For n=2m+h with 0≤h≤floor(m/2), take h disjoint unweighted pentagons and m−2h isolated edges. A pentagon has three positive and two negative eigenvalues, using its cyclic eigenvalues 2cos(2πj/5); an edge has one of each sign. The graph has nonpositive count m and e=m+3h=b_m(n)+h. In particular a stronger uniform coefficient than one in front of n−2m is impossible. For m=4 and n=9 through 15 the theorem gives 7,10,13,16,20,24,28 edges. This sharpness concerns weighted graphs, irrespective of realizability as stationary selected-face graphs.

Run `node verify_pair_inertia_edge_bound.mjs`. The exact integer congruence diagnostic enumerates all simple graphs through six vertices at two weighting rules, checks the odd-cycle inertia controls, and verifies the displayed sharp-family counts for m≤20.