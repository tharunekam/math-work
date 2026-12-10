# Conditional reduction: five distant points give a Petersen double cover

Session: sess-20261210-0059-a615. This is an exact finite diagnostic and a mathematical reduction. It is not a Lean checker receipt and does not prove the missing existence premise.

## Conditional result and boundary

Suppose a valid 35 by 35 cubic incidence graph of girth at least ten contains **five points pairwise at distance at least six**. Equivalently, its four-regular distant relation D contains a K5 component. The following reduction takes the classification under this premise down to 64 signed Petersen lifts and five small perfect-matching domains. The finite search checks each signature and finds only 18 labeled realizations after normalizing the lift. Every one has an explicit isomorphism to an upstream canonical matrix.

The transpose works too: it suffices to find five pairwise distant points **on either side**. Proving this for every candidate, or excluding candidates with no such component by another argument, remains open in this work. The three canonical examples alone cannot establish existence for arbitrary candidates.

## Derivation

Let C be point collinearity, so C is six-regular, has no quadrangles, and each neighborhood induces three disjoint edges. Its distance-three relation D is four-regular. Write S = {s₀,…,s₄} for a K5 in D.

1. Put Gᵢ = N_C(sᵢ). Each has six points. These five sets are disjoint and avoid S because the centers are pairwise at distance at least three in C. Their sizes sum to 30, so they partition the complement of S.
2. Every vertex u in Gᵢ has exactly one C-neighbor in each Gⱼ for j≠i. Indeed, sⱼ has exactly four distant points, all other centers, so u is at distance two from sⱼ. There is exactly one common neighbor, by absence of quadrangles. Within Gᵢ, u has one mate on its unique line through sᵢ. This accounts for all six neighbors of u: one center, one mate and four points in the other groups.
3. Remove the 15 center lines. Each of the 20 remaining lines contains three points from three different groups: a pair from the same group would either duplicate a center line or create an extra adjacency inside Gᵢ. Every pair of groups occurs on exactly six remaining lines, since the bipartite adjacency between them is a perfect matching.
4. Each triple of groups occurs exactly twice. To see this without linear algebra, fix a pair of omitted groups i,j. There are 20 transversal lines. Each of groups i,j occurs on 12 lines (six points, each incident with two transversal lines). The two groups co-occur on six lines. Hence 20−12−12+6 = 2 lines omit both groups.
5. Label each transversal line by its omitted pair of groups. There are ten labels with two lines above each label. Make a graph H whose vertices are those 20 lines, with an edge for each of the 30 noncentral points joining its two transversal lines. The two triples through a point in Gᵢ meet precisely in i: its remaining four collinear neighbors are in four different groups. Thus the two omitted pairs are disjoint. Conversely, at a line with a given omitted pair, its three points yield distinct choices for the other omitted pair, one for each represented group. H projects locally bijectively onto the graph of disjoint two-subsets of five elements, namely the Petersen graph.
6. A two-sheeted cover of this connected ten-vertex, fifteen-edge graph is encoded by one swap bit per base edge. Independently exchange sheet names above base vertices to make all nine edges of a spanning tree unswapped. The remaining six bits give exactly 64 signatures, including the disconnected double cover.
7. Each color i (the unique group omitted from the union of the endpoint labels) has six lifted edges. The center lines pair these edges into three unordered pairs, so there are 15 perfect matchings for each color. Conversely a choice of those five matchings and a lift reconstructs all incidences.

## Actual finite computation

Run `node check_lifts.js` in this directory. It reads the sibling canonical source receipt pinned to Git blob `c8d6e2b17edd334aca4e02370ba035aa93f27e95`. All calculations use integer or exact bitset operations.

The graph test rejects any two distinct points with two common neighbors. Partial collinearity is monotone under adding the pending matching edges. Consequently a square found while testing one or two color matchings remains a square in every completion. The search computes single-color and pairwise compatibility and extends partial assignments using those necessary conditions. It also verifies the complete graph condition at every surviving leaf. For each normalized realization it constructs all 35 incidence rows and checks the model isomorphism pointwise.

| Quantity | Result |
| --- | ---: |
| Signed double covers tested | 64 |
| Recursive matching-search nodes, including roots | 222 |
| Nontrivial signatures with a solution | 0 |
| Normalized completions of the trivial double cover | 18 |
| Mapped to canonical model 0 | 2 |
| Mapped to canonical model 1 | 10 |
| Mapped to canonical model 2 | 6 |
| Exact incidence entries checked for the 18 saved witnesses | 22,050 |

The witnesses in `lift-census.json` are candidate-to-model bijections; their inverses give the direction used by the upstream Supports predicate. Both the point and line maps are checked for bijectivity. The model point-side D-component sizes are 30+5, 30+5, and 10+10+10+5. The dual sizes are 20+15, 15+20, and 5+10+10+10.

This route avoids assuming that **all** components of D are cliques. A single K5 component is sufficient, and the diagnostic explains why it is a useful structural target.
