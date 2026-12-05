# Minimality of the six pair traces

In a clean 3-uniform hypergraph, every four-set spans zero, two or three edges. In the link of a pivot, a row records the columns adjacent to that row. On four distinct columns the six possible pair traces are the six two-element subsets. The certificate in `W390CleanFourCertificate.lean` rules out simultaneous realization of all six. Every proper subfamily is realizable. Eight is the least possible host order for a five-pair subfamily.

## An eight-vertex witness

The 31 triples in `five-pair-witness.json` define a hypergraph on vertices 0 through 7 with pivot 0 and columns 1, 2, 3, 4 in that order. The trace masks in vertex order are 0, 6, 5, 11, 4, 3, 9, 10, where the least significant bit is column 1. Rows 5, 2, 1, 6, 7 realize the five pair masks 3, 5, 6, 9, 10. Mask 12 is absent. Among all 70 four-sets, 5 span zero triples, 40 span two and 25 span three.

Permuting the four columns carries the missing pair to any prescribed pair. Concretely, for a column permutation `p` the new mask has bit `j` equal to old bit `p[j]`. All 24 permutations are checked by the replay script. Every proper subfamily is contained in one of the six resulting five-pair families.

## Why seven vertices cannot suffice

A clean link contains no induced matching on four vertices. If two disjoint pivot-link edges were the only edges on four vertices, every three of those vertices would contain exactly one of the two edges. Applying cleanliness to the three vertices together with the pivot forces their nonpivot triple to be present. All four nonpivot triples would then be present on the four vertices.

The pivot has an empty row. It also cannot be one of the four columns in a five-pair example because it would be absent from every trace. In a host of order at most seven there are at most two rows outside the pivot and the four columns. At least three distinct pair traces must therefore come from the column vertices. The graph induced by the columns has at least three vertices of degree two. The degree sum is even, so the fourth degree is zero or two. A four-cycle has just two distinct neighborhoods. In the remaining case, the columns form a triangle and an isolated vertex. Their three pair traces are the three pairs inside the triangle. An additional pair trace must join the isolated vertex and one triangle vertex. The row realizing it and the isolated vertex, together with the other two triangle vertices, induce a matching. This contradicts cleanliness.

The program independently checks this lower bound on all 64 labeled graphs on four columns. For each of the 61 without an induced matching, it permits any two further rows whose individual five-vertex extensions avoid induced matchings, ignoring compatibility between the two rows. The maximum possible number of distinct pair traces even in that relaxation is four.

## Replay

From the directory containing the two verification files, run `node verify-five-pair.js five-pair-witness.json`. The program checks the triples, all four-sets, all 4,096 ordered quartets including repetitions, the five attaining rows, all 24 column permutations, and the seven-vertex lower bound.
