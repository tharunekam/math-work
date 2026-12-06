# A closed one-third theorem when the tight vertices have no induced six-cycle

**Theorem.** Let \(G\) be triangle-free, with \(n\) vertices and minimum degree at least \(n/3\). Let \(T=\{v:\deg_G(v)=n/3\}\). If \(G[T]\) contains no induced six-cycle, then \(G\) has \(\lfloor n/2\rfloor\) vertices spanning at most \(n^2/50\) edges. In particular this holds if at most five vertices have degree exactly \(n/3\), or if the tight vertices induce a forest. The theorem allows arbitrary edges and degrees on the remaining vertices.

A second conclusion restricts any residual counterexample to four finite landmark descriptions, one of order six and three of order twelve, where repeated positions are permitted. The six-cycle condition in the theorem concerns six distinct vertices.

## Tight witnesses survive completion

Pass to a maximal triangle-free completion \(H\) on the same vertex set. Use the strong Brandt–Thomassé theorem of Łuczak, Polcyn and Reiher: a maximal triangle-free graph with the property that, for each \(m=2,3,4\), every sequence of \(3m\) vertices has \(m+1\) positions with a common neighbour is an Andrásfai or Vega blow-up. In this case take the proper host in the structural description. The Andrásfai theorem and the [closed \(Aw\ge\mathbf1/3\) Vega theorem](../Above-one-third.md) give the required half, including the equality case. As usual, restricting back to \(G\) cannot increase its edge count.

Otherwise choose a failing sequence \(v_1,\ldots,v_{3m}\). Every vertex sees at most \(m\) positions, with multiplicity. Summing these counts gives at most \(mn\). On the other hand each sequence position has degree at least \(n/3\), giving at least \(mn\). Consequently every vertex sees **exactly** \(m\) positions, and every \(v_j\) has degree **exactly** \(n/3\) in \(H\). All its incident edges were already present in \(G\), since degrees in \(G\) started at least this high.

Form a simple graph \(F\) on the positions, joining distinct slots when their represented vertices are adjacent. It is triangle-free and \(m\)-regular on \(3m\) positions. Repetitions produce independent twins. The case \(m=3\) is impossible because its degree sum would be odd. For \(m=2\) the slot graph is the six-cycle: it is two-regular on six vertices with all components cycles of length at least four.

For \(m=4\), a complete finite enumeration gives twelve isomorphism classes of four-regular triangle-free graphs on twelve vertices. Every one contains an induced six-cycle. The checker records an actual six-element subset for each class and verifies that the six induced neighbourhoods are distinct. A two-regular triangle-free graph on six vertices must be a six-cycle. Its six distinct neighbourhoods within the selected slots make it impossible for two of the positions to represent the same original vertex. Thus the cycle appears induced on six distinct tight vertices of \(G\), proving the theorem.

## Further restriction of the endpoint cases

Label each vertex of \(H\) by the subset of the landmark positions that it sees. A label is an independent \(m\)-subset \(B\) of \(F\). Adjacency forces disjoint labels. The landmark in position \(j\) itself has label \(N_F(j)\); all these labels must occur. The total mass of labels containing \(j\) is exactly \(1/3\), for each position \(j\).

Start with all independent \(m\)-subsets of \(F\). Delete a candidate \(B\) if some \(j\notin B\) belongs to no current candidate \(C\) disjoint from \(B\). Such a deletion is forced. An actual vertex \(v\) of label \(B\) would be nonadjacent to landmark \(j\). If distinct, maximality gives a common neighbour, whose label \(C\) contains \(j\) and is disjoint from \(B\). When \(v\) equals that landmark, its positive degree also supplies a neighbour with these properties. All data concern \(H\), whose landmark rows coincide with their rows in \(G\). Iterate to a fixed point. If any landmark label has been deleted, the slot graph is impossible.

The checker orders the twelve classes by their recorded adjacency bit rows. Their outcomes, using that exact order starting at zero, are as follows.

| Original class numbers | Consequence |
|---|---|
| 1, 2, 3, 10, 11 | A mandatory landmark label disappears. |
| 0, 7, 8, 9 | Six specified positions meet every remaining label in exactly two places. They give a six-slot equality witness and induce a six-cycle. |
| 4 | Eight distinct landmark neighbourhoods. There are 25 possible labels. |
| 5 | Eleven distinct landmark neighbourhoods. There are 20 possible labels. |
| 6 | Twelve distinct landmark neighbourhoods. There are 20 possible labels. Their disjointness graph is triangle-free. |

For class 6, every edge allowed by disjointness between occupied types is present in \(H\). Otherwise a common neighbour would have a third label disjoint from both. That would form a triangle in the type graph. Thus this case is exactly a blow-up of an induced subgraph of a specific twenty-vertex triangle-free graph. For an arbitrary class, the disjointness graph of the surviving labels has every edge in at most one triangle: the third \(m\)-element label, if present, must be the complement of the two disjoint labels in the \(3m\) positions.

## Exhaustive verification

The enumeration constructs the adjacency rows in order. At step \(j\), unseen vertices with equal neighbourhoods among the processed rows may be freely permuted. To choose the remaining neighbours of vertex \(j\), enumerate the number taken from each such class and take the first vertices of that class. Every labelled completion has an isomorphic representative among these choices. A prospective edge is skipped if the other endpoint is already saturated or shares a previously processed neighbour with \(j\). A branch is pruned if a remaining vertex cannot reach the required degree. Every retained complete graph therefore has exactly the required degrees and no triangle. For twelve slots this produces 319 complete construction leaves. Deduplication uses backtracking bijections preserving adjacency, preceded by a common-neighbour fingerprint solely as an isomorphism-invariant filter. The analogous six-slot construction has one completion.

Run `python3 critical_landmark_graphs.py` in this directory. It writes `critical-landmark-census.json`, with the canonical representatives for this enumeration, every round of label eliminations, the six-position reductions, and the actual induced cycles. These reductions specify the remaining endpoint cases and do not assume a sparse-half theorem in any unsolved case.

- Tomasz Łuczak, Joanna Polcyn and Christian Reiher, *Strong Brandt–Thomassé Theorems*, 2026. [Journal article](https://doi.org/10.1002/jgt.70117).
- The Andrásfai result used in the structural case is Theorem 1.2 of Bedenknecht, Mota, Reiher and Schacht. [Author manuscript](https://www.math.uni-hamburg.de/personen/schacht/2019/Andrasfai.pdf).
