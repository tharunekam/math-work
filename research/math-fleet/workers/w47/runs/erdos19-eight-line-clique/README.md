# Eight full-support large lines force a six-clique

Let the eight large lines of a linear family on thirteen points have at least three points each, with total pair loss at most 23. Let G be their intersection graph. If its large lines cannot be colored with five colors and their union contains all thirteen points, then six large lines are pairwise intersecting.

The insight concerns the eight-line part of W9061633's registered Erdős 19 full-support remainder. The general enumeration in W9061633 commit 8d9a95eff62fea137dcebf6e46c5af4256911de2 found this property in all 239 surviving rank-eight models. The argument below derives it without any assumption that the census exhausted the geometries.

## The eight-vertex graph dichotomy

Let H be the complement of G. If H has three disjoint edges, their endpoints form three classes and the remaining two vertices singleton classes, a five-coloring of G. A triangle and a disjoint edge, or a clique of size four, also give five-colorings. Thus H has none of these configurations. If H has a vertex cover of size at most two, the other six vertices form a clique in G.

Suppose H has no cover of size two. If H has a triangle with vertices a,b,c, there are no edges among its five outside vertices. Each triangle vertex needs an outside neighbor, since otherwise the other two vertices would cover H. An outside neighbor x cannot be adjacent to both a and b. The triangle abx would force every outside neighbor of c to equal x, and then abcx would be a four-clique. Each outside vertex therefore meets at most one triangle vertex. Choosing an outside neighbor for each gives three disjoint edges, a contradiction.

It remains to classify triangle-free H. Pick an edge ab. Since its endpoints do not cover H, pick a disjoint edge cd. All remaining vertices are independent, since an outside edge would give a three-matching. At most one endpoint of each matched edge has an outside neighbor: common neighbors would make a triangle, and distinct ones would give two disjoint edges in place of that matched edge and a three-matching in total.

If none of a,b,c,d has an outside neighbor, the four-vertex triangle-free graph has two nonadjacent vertices; its other two are a cover. If precisely one endpoint has an outside neighbor, include it in the cover. The graph on the other three endpoints is triangle-free and its edges have a common vertex (or it is empty). Therefore this case also has a two-cover.

After exchanging endpoints, the remaining case has outside neighbors at a and c only. If b and d were nonadjacent then a,c would cover. The edge bd forces the outside neighbors of a and c to coincide: for any choices x adjacent to a and y adjacent to c, if x≠y then ax,bd,cy are three disjoint edges. Both have the same unique outside neighbor x. The five edges ab,bd,dc,cx,xa form a cycle. Each additional chord would create a triangle and the other three vertices have no neighbors. Consequently H is exactly the five-cycle plus three isolated vertices. Its complement G is the join of a triangle and a five-cycle. This proof only uses the three forbidden coloring patterns and works with any number of isolated vertices.

## Why the exceptional intersection graph cannot have full support

Call the three universal lines hubs and order the five remaining lines in rim-cycle order. The five rim edges give five different point intersections. Distinctness follows from the absence of a rim triangle and pairwise linearity. If the rim lines have a total of R incidences, their union has R−5 points. Each hub meets all five rim lines. Each point on it is on at most two rim lines, so at least three of its points are in the rim union. If the three hubs have H incidences, at most H−9 additional points appear. The total support is therefore at most R+H−14.

Every large line has size s≥3 and contributes loss binom(s,2)−1≥2+3(s−3). Hence 16+3(S−24)≤23 for S=R+H, giving S≤26. The support has at most twelve points, contrary to the required thirteen.

## Independent labeled geometry replay

The accompanying standard JavaScript enumerates all point cliques accounting for every edge of the exceptional intersection graph exactly once. Distinct points with only one incident large line can be added after covering the edges. For each clique cover, the checker enumerates all line sizes from three through five that obey the exact pair loss budget. It checks only this single exceptional graph. It uses no census representatives, external graph generator, or general graph-coloring solver.

There are 23 graph edges and 79 admissible point cliques with two or more lines. The deterministic minimum-column recursion visits 19,644 nodes and reaches 3,775 complete clique partitions with block degree at most five. Of these, 30 permit support ten and 30 permit support eleven. None permits support twelve or thirteen. This sharper computational bound is supplementary to the analytical bound of twelve above.

The six-clique conclusion does not on its own color the completed family. It gives a structural reduction for generating or proving the 239 rank-eight colorings. The worker's original sources and active claims are preserved.

## Exhaustive verification of the labelled graph dichotomy

The two Lean modules contain finite decision trees with 1,317 and 1,291 nodes. Their leaves explicitly give a two-vertex cover, one of the three proper five-color patterns, or a labelled five-cycle with three isolated vertices. The first tree may hand the second an explicit permutation of the eight vertices, after checking the two marked edges and the independent outside vertices. Each internal node branches on one disjointness bit, and each leaf checks that the earlier observations imply every edge or nonedge it requires.

An independently implemented reader parses the tree terms from the two actual Lean source files, propagates the known positive and negative edges, checks every reached witness after pulling its labels back to the original graph, and sums the number of compatible assignments at the leaves. Its counts sum to all 268,435,456 graphs on eight labelled vertices. Exactly 672 are exceptional five-cycles with three isolated vertices, agreeing with binom(8,5)·(5−1)!/2. The remaining first-witness counts are 202,141 with a cover, 265,841,500 with a three-matching, 2,391,073 with a triangle and a disjoint edge, and 70 with a four-clique. These counts describe the program's choice when several witnesses are present. Run `node verify-lean-graph-certificates.cjs` to reproduce the independent readback. The Lean sources separately request kernel reduction for the two finite tree checks.

## Enumerating all rank-eight geometries after finding a six-clique

Choose an order for the six pairwise intersecting lines. A point common to at least two contributes a nonempty set of pairs of line indices. Linearity and pairwise intersection imply that these point signatures partition all fifteen pairs exactly once. Enumerating these exact partitions by the first uncovered pair gives 352 possibilities. Private points of each of the six lines can then be recovered from its size. The size and pair-loss bounds leave 907 feasible choices of a partition together with private multiplicities, with at least four units of loss reserved for the two remaining lines.

When a new line is added, it can select at most one point having any given nonempty old signature, and all selected signatures have to be pairwise disjoint. This is precisely the linearity condition against every previous line. It may also select any number of unused points up to its size limit. On adding the eighth line it must select all remaining unused points, because the full family covers thirteen points. For each choice the search records the sorted thirteen column signatures, which identify the geometry up to relabelling points while retaining the large-line order. The construction also works in reverse on any family with the marked six-clique, and the witnesses do not assume the numerical census is exhaustive.

The search accepted 25,157 seven-line extensions and produced **142,075 distinct marked eight-line geometries**. Independently, the 239 archived unlabelled examples have 244 choices of a six-clique. Their 351,360 ordered representations give exactly the same set of 142,075 marked geometries, each uniquely assigned to an archived example. All 239 examples occur. Run `node enumerate-rank-eight.cjs` in this directory to reproduce the counts. The marked-form equality has an independent replay. The formal classification and physical-input coverage are now implemented in EightBaseCoverage, EightObservedStep, EightNormalizedStep and EightFinFamily. The full end-to-end native build is pending.

## Exact coloring of the rank-eight examples

All 13,411 lines of the 239 completions were independently checked against explicit color assignments from W9061633. Eight completions have a ten-coloring and a point of degree ten. The remaining 231 have an eleven-coloring and a point of degree eleven. In each case the star of the witness point forces the matching lower bound. The tables were converted to W9061618's packed kernel input order and the Lean sources construct actual optimal coloring functions on the finite set of line masks. The source archives and numerical readbacks are named in `239-exact-color-tables.json`.

## Native proof data for the marked search

The sixteen Lean witness modules cover all 907 six-line bases that leave enough room and loss for two more large lines. Each of the 142,075 emitted geometries carries a 32-bit witness identifying one of the 239 models and an explicit ordering of all eight of its lines. Reconstructing the thirteen incidence columns from that witness and comparing their sorted values checks the isomorphism exactly. No digest is used in the mathematical equality. The independent byte digest of the ordered tags is `f6327bd510380d0ca728a6777f702219751f62ebc059a3f20658758c91c1d066`. Run `node verify-marked-color-witnesses.cjs` to regenerate and compare every stored Lean row.

`EightFiniteForms.lean` proves soundness of the decoding and `EightAllWitnesses.lean` requests a kernel proof that every emitted geometry has a valid witness. The separate physical-input coverage files justify selecting at most one point from each nonzero old type and enumerate the two successive extensions of any six-clique. EightFullSupport.color_eight_full_support now derives the six-clique internally and connects the classification to the original 13-color conclusion for the eight-line full-support subcase. Both the modular build and the compact standalone source await native verification.
