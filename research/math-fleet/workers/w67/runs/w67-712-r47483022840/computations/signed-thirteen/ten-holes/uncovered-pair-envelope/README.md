# Uncovered-pair extremal ancestors from seven to nine vertices

Let the uncovered endpoints be A and B. Write K for the ordinary family on all remaining vertices. Its two endpoint links L and R are graphs on this core. An ordinary tetrahedron uses zero or one of A,B, since no ordinary triple meets both. Thus each endpoint link independently has to contain no triangle indexed by an edge of K. Copying one endpoint link to the other preserves tetrahedron-freeness and the uncovered pair. At an extremal edge count this forces the two links to have the same number of edges.

## Seven vertices

The deletion bounds in the ten-point pair-coverage packet give Z6≤12 and Z7≤22. Suppose E7=22. The sum of the five ordinary counts after deleting a core vertex equals 2|K|+3(|L|+|R|)=66−|K|, hence |K|≥6. Since M5≤7 and the two link sizes are equal, |K|=6 and each link has 8 edges. Its complement consists of two pairs. Every ordinary core triple must contain one of them; each pair belongs to just three of the ten possible triples. To cover six triples the pair stars must be disjoint. Consequently the two missing pairs have disjoint endpoints and every triple through either pair is ordinary. All four triples on their four endpoints are then ordinary, a contradiction. The source also checks directly all 45 pair selections and the six-element legal cores on five points using ordinary kernel reduction.

## Eight vertices

Z7≤21, M7≤23 and deletion averaging give Z8≤34. At E34 the six nonendpoint deletions sum to 3|K|+4(|L|+|R|)=136−|K|≤126. Hence |K|≥10. A deletion of one endpoint has at most 23 ordinary triples, and the two link sizes are equal. Thus either |K|=10 and |L|=|R|=12, or |K|=12 and |L|=|R|=11. One endpoint's omitted pairs are a 3- or 4-subset of the 15 core pairs and must meet every ordinary core triple.

There are 1,820 such pair subsets. Across the 455 three-pair and 1,365 four-pair sets, the direct search tests 39,245 feasible-size ordinary cores before imposing tetrahedron-freeness. There are 420 labelled admissible pairs (K, missing link), in three vertex-permutation orbits. With the pair and triple indices ordered by increasing six-bit vertex-set masks, the three representative pairs (missing-mask,core-mask) are (76,78078), (1100,81150) and (1108,96747). Every admissible K has exactly one permissible missing link. Thus the two endpoint links must coincide in every equality case, and exactly the three eight-point canonical parents occur after relabelling.

The program separately enumerates all 720 vertex permutations from the core representatives; each labelled witness has a concrete vertex permutation. The three canonical eight-point images include the original endpoints. The code checks both directions of each incidence-set equality.

## Nine vertices

For E51 with an uncovered pair, a nonendpoint deletion must have at least 34 edges, since 7·33+2·36<6·51. The old uncovered pair must stay absent in the new link, leaving 27 possible link indicators. The new link has 17 pairs, and each of the 34 ordinary parent triples forbids selecting all three of its pairs. Exactly seven labelled links survive on the three parents, distributed 1,3,3. Under explicit nine-vertex permutations they give exactly three E51 graphs. The exact integer certificate for exhaustiveness is in companion tree 8687870703f3236959569969f064c3b623da775d. The three final E51→E73 branch certificates are in a05ab9d279c6645da9b8b637ee4d3bcde0c2bb80.

## Lean sources

`TwoMarkedVertices.lean` models triples and quadruples by their number of distinguished endpoints, and proves that copying a link preserves ordinary tetrahedron-freeness. `MarkedCore.lean` proves the exhaustive six-core decisions using ordinary kernel reduction and proves uniqueness of the pair cover. `MarkedRelabelling.lean` records the three base-to-eight and seven eight-to-nine vertex permutations. `MarkedAncestor.lean` gives a typed transfer from labelled core and endpoint-incidence predicates to an explicit permutation onto one of the canonical eight-point parents.

All four are candidate Lean sources pending external compiler receipts. The closed mathematical result is supported by direct from-four native reconstruction and independent final link algorithms in 1d0e149492fe6fe1f41b473f65a23620db4e583a.
