# Optimal orientations of the 219-edge and 273-edge residuals

The supplied ordinary rosters contain 1,833 fourteen-vertex representatives with 219 edges and at least 66 admissible arcs, and 105 fifteen-vertex representatives with 273 edges and at least 76 admissible arcs. Their threshold audits exclude another arc at the respective orders. The following counts distinguish all labeled orientations of each representative, including orientations related by its automorphisms.

| Vertices | Ordinary edges | Arcs | Families | Orientations | Exceptional triples in every orientation |
| --- | --- | --- | --- | --- | --- |
| 14 | 219 | 66 | 1,833 | 39,180 | 21 |
| 15 | 273 | 76 | 105 | 225 | 27 |

A blank pair has neither direction. An outgoing fork consists of two edges directed from one of three vertices to the other two. An exceptional triple contains neither an ordinary edge nor an outgoing fork. Every exceptional triple in both rows has at least two blank pairs, and every triangle of blank pairs is exceptional.

On fifteen vertices all 225 orientations have three blank components of size five. Two components are complete and the third lacks one edge. The fourteen outdegrees of five and single outdegree of six account for 155 distinct forks. The 27 blank triangles exhaust the exceptional triples. Consequently the directed arcs determine the entire ordinary graph. On fourteen vertices the analogous reconstruction using only forks and blank triangles works for 8,384 of the 39,180 orientations.

## Enumeration

For each vertex, the direction rows are precisely the independent subsets of its ordinary link. For a set of available destinations and its first vertex, the maximum row size is the larger of the maximum without that vertex and one plus the maximum after removing both it and its link neighbors. This recurrence enumerates every independent destination set. The search fixes one complete row at each step and prohibits its reverse arcs in subsequent rows. The sum of the maximum remaining row sizes bounds every continuation. The search discards exactly the branches whose upper bound falls below the requested threshold. It examined 137,659,136 nodes for the fourteen-vertex roster and 151,464,176 nodes for the fifteen-vertex roster.

The independent-partition calculation examines all vertex subsets. In a partition into three independent parts maximizing the sum of their pair counts, a vertex that can move into a largest part increases that sum. Where a singleton part is possible the calculation retains all candidate largest parts. Each partition gives all forward arcs within each block under a linear order, together with an arc from each block's sink to the next block's source. Among all 23,712 ordinary fifteen-vertex 273-edge classes, 21,880 have independence number six and 1,832 have independence number seven. Exactly 2,260 admit no three-part independent partition.

For two disjoint blank pairs there are four triples in their union. At most two can contain an outgoing fork, since a vertex from one pair dominating both vertices of the other pair prevents either of those vertices from dominating it. Thus at least two of the four triples are either ordinary or exceptional. Different pairs of edges of a fixed blank matching charge disjoint sets of triples. The matching calculation maximizes this lower bound after accounting for triples already forced exceptional by two incident blanks. Its additional contribution on every supplied single witness of both rosters was zero.

## Reproduction

Run `python verify_residual_shapes.py INPUT OUTPUT` with the two threshold rosters, their single-witness row files, and the complete ordinary 273-edge list under the names recorded in `shape-receipt.json`. All ordinary words use lexicographic ordering of increasing vertex triples. The first column of `273-76-all-orientations.tsv` indexes `273-76.txt` from zero. Each successive decimal integer is the mask of destinations of its source vertex.

The optional command `residual_compression 15 INPUT/273-76.txt OUTPUT/273-76-all-orientations.tsv` evaluates every support and every convex compatible-pair elimination. The smallest worst-case terminal order is 15 on eleven orientations, so a reduction to a fixed small colour count by these eliminations alone does not cover the entire tier.
