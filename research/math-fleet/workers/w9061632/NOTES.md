# A finite coloring census for twelve-point large-block support

The registered problem is `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3`. Its ground set has 13 points. A **large block** contains at least three points. The union of the large blocks has size 12. A proper edge coloring gives different colors to every two intersecting blocks. The parent asks for 13 colors under additional cardinality, critical-core and non-five-colorability assumptions. The 2023 paper of Kirchweger, Peitl and Szeider established the encompassing 13-point, 55-or-more-block range by SAT modulo symmetries (Theorem 14). This computation gives explicit colorings and a classification by the number of large blocks. [Kirchweger, Peitl and Szeider (2023)](https://doi.org/10.4230/LIPIcs.SAT.2023.13)

## Recovering every two-point block

Each unordered pair of points occurs in exactly one block, by pair coverage and linearity. Given the family of large blocks, all remaining blocks are therefore determined. Insert every two-point set that lies in no large block. If a block has size (s), its contribution to the drop in total lines from the 78 pairs is (s(s-1)/2-1). Writing (t,q,b) for the numbers of triples, quadruples and quintuples gives
[
  2t+5q+9b=78-|L|\le 23.
]

The search fixes point 12 outside the large-block support. Every reported positive coloring is checked on the full completed family, including its twelve lines through point 12. These twelve lines intersect at a single point, so 12 is a lower bound whenever our constructive coloring uses 12.

## Exactly six or seven large blocks

Six blocks fail to admit five colors only if every two intersect. Write (S) for the sum of the six block sizes. The inequality (\binom{s}{2}-1\ge3s-7) for (3\le s\le5) gives (S\le21). If every point has multiplicity at most three in the six blocks, counting their 15 intersections gives
[
 15=\sum_v\binom{d_v}{2}\le\tfrac32\sum_v(d_v-1)
   =\tfrac32(S-12)\le 13.5 ,
]
where the sum is over the twelve support points. A point in exactly four blocks also gives a contradiction. Those four share only their center, so their union has size at most the sum of their sizes minus three. Each of the other two blocks meets all four at distinct points, adding at most its size minus four to the union. The resulting support has size at most (S-11\le10). A point on all six gives support at least (1+6(3-1)=13).

Hence five blocks share a center. The sixth crosses them in five distinct points and is a quintuple. The twelve-point support then makes the five pencil sizes (4,3,3,3,3). Up to relabeling the six masks are 31, 225, 290, 548, 1064 and 2096, where mask bit (i) denotes point (i). Their completed linear space has 56 blocks. Its archived table uses twelve colors.

On seven blocks, two disjoint pairs of disjoint blocks would save two colors by sharing one color per pair. Three mutually disjoint blocks would save two colors in a single color class. Thus the graph of *disjointness* has matching number at most one and has no triangle. All its edges share a vertex: any two distinct incident edges determine their common vertex, and an edge missing it would either contain their other endpoints, making a triangle, or be disjoint from one of them. Deleting that vertex leaves six pairwise-intersecting blocks. A six-block pencil inside seven can have smaller support than the full seven-block family, so all smaller supports are retained in the extension calculation.

## Exhaustiveness of the incidence enumeration

Build families in nondecreasing block size. After a partial construction, associate with each already used point the set of old lines containing it. In a new block, two selected old points must have disjoint incidence sets. In particular at most one point can be chosen from each nonempty incidence class. The old points within any one such class are interchangeable while fixing every old block. The algorithm tries every permitted subset of classes and every permitted number of new points up to total support 12.

To identify isomorphic families, refine the point and block partitions by sorted multisets of neighboring colors. Exhaust every remaining ordering inside each block color class. For each ordering, sort the point incidence signatures and take the least tuple. Equal tuples construct an explicit isomorphism by matching equal signature multiplicities. Refinement restricts only permutations within a necessary invariant and the final comparison uses the entire incidence structure. Every actual family has a representative by induction after removal of a largest block.

Five-colorability is tested by complete vertex coloring of the block intersection graph. On the full 13-point family, stop at the first actual coloring using at most 13 colors and check every pair of intersecting lines. Vertex color permutations allow the search to introduce unused colors in numerical order.

The archived 49 six- and seven-block tables were regenerated in two ways. The unrestricted traversal checks every linear packing at these ranks. A second traversal first constructs a six-clique and then adds the seventh line if needed. For six blocks a third independent audit partitions the 15 pairs of block labels by common point. There are 353 labeled pair partitions. Combining them with the six budget-admissible nonincreasing block-size profiles again gives just the displayed six-block type.

The original hosted workflows retain their native job output. A passing explicit-table check proves the colors for those concrete representatives. The general Lean coverage and transport theorems connect the finite classification to arbitrary original point labels.
