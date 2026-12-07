# A direct ten-point uncovered-pair bound

Let G be a tetrahedron-free 3-uniform hypergraph on ten vertices. If some pair lies in no edge, then G has at most **72** edges. The example in `receipt.json` has exactly 72 edges and leaves the pair {8,9} uncovered. More generally, an arbitrary pair in an E-edge tetrahedron-free ten-point hypergraph lies in at least E−72 edges: deleting just the edges through that pair preserves tetrahedron-freeness and leaves it uncovered.

## Reduction to eight vertices

Delete the uncovered pair. Let K be the remaining core and let L be the larger of the two ordinary graph links on its eight vertices. Define B to be the complement of L, with m edges. The total edge count is at most |K|+2(28−m). Each core triple must contain an edge of B, since a triangle in L together with its centre would form a tetrahedron if the core triple were present. Consequently a 73-edge counterexample requires at least 17+2m core triples, all meeting B.

Counting the four-sets of the core gives 5|K|≤3·70, hence |K|≤42. Thus m≥13 is impossible. For smaller m the calculation inspects simple graphs B on eight vertices, independently of any smaller extremal hypergraph catalogue.

## Finite calculation

For each representative B, start with every triple containing an edge of B. For each four-set having all four of its faces present, record a clause requiring at least one of these faces to be removed. If N triples are initially available, the deletion budget is N−17−2m. At each branch the solver rejects a negative budget or a family of more disjoint clauses than the remaining budget, then branches on the four possibilities for hitting an unhit clause. No feasible assignment survives.

The 3,793 representatives cover all 76,717,268 labelled graphs with at most twelve edges. A second procedure floods their labelled orbits with the seven adjacent transpositions. A 2²⁸-bit bitmap tests disjointness. At every m the number of visited graphs equals the binomial coefficient (28 choose m). This checks the roster independently of the partition-refinement generator. The search visited 291,873 nodes and made 219,721 disjoint-clause prunes.

Run `node verify.js` from any directory. The replay checks the record of every graph, every labelled orbit, and the sharp example. Graph codes use bit j(j−1)/2+i for pair i<j. The ten-point witness lists triple masks. All inputs are local to this directory. The calculation has been replayed with exact integers; formal kernel verification of the full theorem is pending.
