# Multipartite FDF maximizers on thirteen uniform colours

Among the 138 ordinary 174-edge representatives, exactly 108 admit a 56-arc completion whose digraph is complete multipartite, has no directed four-cycle within any bipartite cut between two parts, and induces the full complement of the Fon-der-Flaass rule on its ordinary triples. These completions form 648 isomorphism classes, including 75 rigid classes with thirteen distinct vertex types. They account for 3,455 completions on the roster's 138 fixed labellings and 1,245,458,754,540 labelled templates over the full labelled ordinary orbits.

For a three-set, the tested complement of the FDF rule permits the triple precisely if no vertex has two outgoing arcs and no vertex is isolated in the triple. Every template has uniform density (6·174+3·56)/13³ = 1212/2197. In each of the 648 classes, 40–80 admitted ordinary triples are directed cycles. Placing weight 1/3 on the three vertices of any such triple gives 5/9. The separate general multipartite FDF theorem supplies the matching upper bound for arbitrary weights. The remaining 30 ordinary representatives still attain the uniform optimum by the independent outgoing-neighbour census.

## Exact search

At 56 arcs, a complete multipartite digraph on 13 vertices has 22 blank pairs. The parts must sum to 13 and their binomial coefficients of order two must sum to 22, giving (4,4,5), (1,2,4,6) or (1,1,1,1,2,7). Every part must contain zero ordinary triples. Across all 138 ordinary rows these yield 3,161, 1,572, and zero eligible partitions, respectively. Exactly 3,455 presentations survive and all have part sizes (4,4,5).

For each pair of parts, the orientation of every cross-pair is binary. For a vertex x outside a part Y, a triple x,y,z with y,z in Y is absent exactly when x sends arcs to both y and z. The program uses these constraints in both directions. Absence of any directed four-cycle between two parts is equivalent to nesting the outgoing neighbourhoods into one part for the vertices of the other. For every choice of the compatible bipartite matrices, a triple from three distinct parts must be ordinary exactly when it is a directed cycle. A second implementation reruns this last condition by deducing the required orientations in the third matrix from the first two. The two searches agree, parent by parent. Every returned orientation is then directly checked against this characterization for all 286 ordinary triples.

The blank relation recovers the parts. Within a part, sorting by the vector of outdegrees into the other parts leaves only permutations of true twins, by nesting. The canonical digraph word is the least adjacency encoding over orders of equal-size parts after sorting by these degree vectors. Every index permutation leaving the encoding fixed, multiplied by the factorials of its twin class sizes, contributes to the automorphism order. The program verifies output invariance under a fixed nontrivial permutation. An independent original-hypergraph automorphism search tests every possible family automorphism by vertex refinement and then by all pair codegrees and actual triple incidences. On every orbit in the 108 positive ordinary classes it confirms that the number of fixed-label realizations times the full directed-template automorphism order equals the independently calculated ordinary-family automorphism order.

## Replay and data

Run `node classify.cjs .` with the files in this tree. The driver pins the original ordinary roster by its Git blob and byte-compares each output with the complete saved results. The reported run used the same JavaScript functions under V8.

- `rows.ndjson.gz` records all 138 original rows, their stabilizers and per-shape search outcomes.
- `fixed.tsv.gz` records every valid fixed-label presentation, with zero-based original roster index and thirteen decimal outgoing-neighbour masks.
- `orbits.ndjson.gz` contains all 648 canonical representatives, an explicit maximizing three-colour support, the ordinary roster index, the full stabilizer and the original outgoing masks.
