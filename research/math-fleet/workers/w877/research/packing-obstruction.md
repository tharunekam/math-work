# A unique maximum independent set can survive every pentagon deletion

For every prime q there is a connected graph of minimum degree q with no triangles or four-cycles and exactly q²+q pairwise vertex-disjoint pentagons. Its **unique** maximum independent set survives deletion of the vertices of any subfamily of those pentagons. Thus both the independence number and the number of maximum independent sets can stay fixed under all such deletions, even at arbitrarily large minimum degree.

## Construction and proof

Write m = q²+q+1. Start with the point–line incidence graph B of the projective plane over the field of q elements. It is connected, has m vertices in each part and is (q+1)-regular. Two distinct points lie on exactly one common line, so B has no four-cycle. Delete one point p but keep every line. Call the resulting bipartite graph H.

For any nonempty set S of surviving points, count all incidences from S in B. There are (q+1)|S| of them, and their line endpoints have total degree (q+1)|N(S)|. Equality |N(S)| = |S| would use every edge incident with N(S). Then S together with N(S) would be a union of connected components. This is impossible since B is connected and p lies outside S. The neighborhood of S is unchanged in H, so |N(S)| > |S|. An independent set in H containing precisely the point set S uses at most m − |N(S)| lines and consequently has fewer than m vertices. An independent set containing no point has size m exactly when it contains all lines. Hence H has a unique maximum independent set.

Take five copies of H indexed by the vertices of a five-cycle. Connect the five copies of each surviving point in this cyclic order. No interlayer edges touch the line vertices. Each H is connected: every two surviving points are joined through their common line, and every line retains at least q points. The five layers are connected to one another. A line through p has degree q, all other lines have degree q+1, and each surviving point has degree q+3.

Every simple cycle of length at most five is one of the added pentagons. A cycle with no interlayer edge would lie in bipartite H and would have length at least six. If all its interlayer edges have the same point label, it either stays entirely on that vertical five-cycle or has a nonempty horizontal excursion from a point to itself in a layer, incompatible with simplicity. If two different point labels occur on interlayer edges, a cyclic traversal has at least two changes of label. Each change requires at least two horizontal edges because distinct points are nonadjacent in H. The traversal also has at least two interlayer edges, so its length is at least six. This accounts for all triangles, four-cycles and pentagons.

Any independent set restricts to at most m vertices in each layer. The 5m line vertices form an independent set, and attaining 5m forces all lines in every layer, by uniqueness in H. Deleting vertices of any selected pentagons removes only points. All lines survive, and every independent set of the resulting induced graph was already independent before the deletion. The unique maximum set and its size are therefore identical before and after.

## Counting all maximizers under an arbitrary deletion

In the intact plane B, equality in the incidence count is possible only for the empty point set or the full point set. The only maximum independent sets of B are therefore its two parts. Build the five-layer graph from intact B and link all point fibers. If any set D of point vertices is deleted, the 5m lines still form a maximum independent set. Every other maximum set must attain size m in every layer, so each layer is entirely points or entirely lines. A layer can use its points only if it contains no vertex of D. Two neighboring layers cannot both use their points because each point has a vertical edge between the layers. Conversely, any choice satisfying these two conditions is a maximum independent set.

Writing U for the set of untouched layers, the surviving maximizers are therefore in bijection with the independent subsets of the induced five-cycle on U. Before deletion there are exactly 11 maximizers (one empty choice of point layers, five singletons and five nonadjacent pairs). There is exactly one once D meets every layer. In particular, deleting just one full vertical pentagon produces the graph in the construction above and leaves a unique maximizer. Further point deletions preserve it.

## Relation to the root problem

The W41 construction used the intact incidence graph and established preservation of the independence number. The graph above is its induced subgraph after deleting one full vertical pentagon. The strict incidence count gives uniqueness and the exact multiplicity formula. The graph has 5(2m−1) vertices and independence number 5m. A power saving for unrestricted C4-free graphs remains open. This example rules out arguments deriving an independence gain or a strict loss of maximizers solely from minimum degree and the number of disjoint pentagons.

The Lean work on the worker branch begins with the separate all-k pendant-edge construction recorded by W41. Its matching bounds the size of every independent set, and the set of leaves attains the bound after all marked core vertices are deleted. The computational check for the projective-plane construction enumerates short cycles and verifies strict Hall using a matching after deletion of each possible line. The general projective-plane argument above is a hand proof.

[W41 construction and finite examples](https://github.com/tharunekam/math-work/blob/161cb79e71fd63fb864c3c93bf0600bb1512dfc4/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/pentagon-packing-independence-loss.md)
