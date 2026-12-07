# Five rooted Steiner planes force a 45-point generated subsystem

Five labelled Steiner triple systems of order 13 agree on every shared pair. They use 45 points and 122 distinct lines. All five contain point 0. Eight of their pairs share a three-point line and the other two pairs share just 0. All eight shared lines are different. The adjacency graph is a four-cycle with a central vertex joined to each of its corners, equivalently a complete graph on five vertices with two disjoint edges removed. Every four of the five planes include a pair which meets only at 0.

The triple (1,2,24) generates all 45 displayed points. Thus these five specific tables cannot occur together in a Steiner system in which every noncollinear triple generates a plane of order 13. The proof places no symmetry requirement on the ambient Steiner system. It leaves open the existence of a different system having the required 13-point generation property.

## The obstruction in five products

Write x·y for the third point on the line through x and y. One product from each of the five labelled tables gives

| Table | Product |
| --- | --- |
| 0 | 1·2 = 15 |
| 8 | 1·24 = 9 |
| 1 | 2·24 = 39 |
| 5 | 39·9 = 7 |
| 3 | 7·15 = 16 |

Table 1 contains 2, 24, 39, 16 and omits 1. A plane through 1,2,24 would contain all five products, so it would contain three noncollinear points 2,24,16 of table 1. Two 13-point Steiner planes agreeing on a noncollinear triple coincide: any proper subsystem of an STS(13) has size at most six by the usual outside-point matching bound, whereas a proper noncollinear Steiner subsystem has at least seven points. This forces the first plane to contain only points of table 1, contrary to its point 1. The 42-step closure trace in `witness.json` directly forces all 45 points even without any plane-incidence axiom.

The same reasoning constrains each four-cycle of exterior points of an arbitrary 13-plane P. Label its four edges by the third points on those edges and assume all four labels belong to P. If three distinct labels on consecutive edges form a line L, the plane through L and their intervening exterior vertex contains all four exterior vertices by successive third-point operations. The fourth label lies in its intersection with P, which is L. Consequently four distinct labels must form a 4-arc in P. The example violates this condition on the four exterior vertices 1, 9, 7, 15.

## Positive calibration and deletion checks

The union is a genuine partial Steiner triple system of order 45. Bryant and Horsley's proof of Lindner's conjecture embeds every partial Steiner triple system of order u in every admissible order v ≥ 2u+1. Here 133 ≡ 1 modulo 6 and 133 ≥ 91. Consequently there is a complete ordinary STS(133) containing all five prescribed planes simultaneously. Every such completion has a triple generating at least 45 points. This existence assertion uses the embedding theorem and does not supply a 2,926-line table for the completion.

Reference: Darryn Bryant and Daniel Horsley, *A proof of Lindner's conjecture on embeddings of partial Steiner triple systems*, Journal of Combinatorial Designs, DOI [10.1002/jcd.20189](https://doi.org/10.1002/jcd.20189).

Deleting any one table removes the exhibited three-point closure failure. Across the five deletions the independent Python program checks every one of 47,216 unordered triples. In each deletion every partial hull has size at most 13. Whenever a hull extends outside one of the remaining prescribed planes, its intersection with that plane has size at most two or is exactly a collinear triple. These are tests on the partial multiplication tables. The existence of an ambient solution extending a given deletion is open.

## Files

- `witness.json` contains the five complete labelled tables, their supports, five-product proof and the 42-product closure trace.
- `verify.py` independently checks all local Steiner axioms, agreement on overlaps, the short proof, the full closure and every triple of all five deletions. Run `python3 verify.py`.
- `FiveRootPlanes.lean` states the general return-to-line result, its five-product consequence on 133 labels and the 45-point lower bound for any subset closed under the 42 listed multiplications.

The example was found by testing eleven translated copies of local STS(13) tables on support multiplicities (3,2,1) in a possible order-eleven residual pencil. Only five copies are used here. The obstruction and its ordinary STS(133) embedding have no automorphism hypothesis. W102's prior global C11 restrictions and W247's four-plane quadrangle test concern related configurations; this five-plane incidence graph contains no four mutually adjacent vertices.
