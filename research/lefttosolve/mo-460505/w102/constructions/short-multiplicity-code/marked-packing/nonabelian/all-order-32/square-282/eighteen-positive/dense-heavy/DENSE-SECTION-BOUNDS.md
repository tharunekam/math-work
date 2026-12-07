# Restrictions on flat sections of the six-full dense set

In the weight-twelve-pivot model with histogram (13,0,21,5) and exactly six full maximum-pair planes, let D consist of the five maxima and 21 heavies. The 22 heavy-only planes, and the other planes with four points of D, all belong to the 72 nonpivot hosts. Among the 325 pairs of D at most four omit a common nonpivot host. Write delta=4-u for the actual number. The parent [saturation argument](../SIX-FULL-SATURATION.md) gives these hypotheses.

**There is at most one coplanar four-set of D outside the nonpivot hosts.** Every solid meets D in at most six points. At most three solids attain six. For all but at most three of the 39 to 43 hosts containing four dense points, projection from the host embeds the other 22 points of D injectively into PG(3,3).

| Vector rank of the flat | Maximum number of dense points, delta at most 4 | Maximum when delta is at most 2 |
| --- | ---: | ---: |
| 3 (plane) | 4 | 4 |
| 4 (solid) | 6 | 5 |
| 5 | 10 | 9 |
| 5, containing a four-dense host | 9 | 8 |
| 6 (hyperplane) | 17 | 17 |

Any hyperplane containing exactly 17 dense points contains at least nine four-dense nonpivot hosts.

## Omitted edges and the unique exceptional four-set

Every point of D is short, and the short points form a cap. Both other projective points on a secant of D are ordinary. Each ordinary point has exactly one host. If two disjoint joined pairs in a planar four-set form a matching, their secants meet at an ordinary point. The two nonpivot hosts therefore coincide, making the four-set a host quadrangle. An exceptional four-set requires at least one omitted edge from each of its three disjoint matchings. These are three distinct omissions. Different planar four-sets intersect in at most two points. Three common points would span the same plane, and PG(2,3) admits no five-point cap. For the latter elementary fact, normalize three cap points to a basis and the fourth to their sum. Every other projective point is on one of the six secants of these four. Thus two exceptional four-sets require at least five distinct omitted edges. In particular there are none at delta at most two.

For a flat of vector rank r let n count its dense points, d its internal omitted dense pairs, and b its four-dense nonpivot hosts. The union of the n points with the ordinary points of all joined dense secants in the flat has exactly

    n^2 - 2d - 3b

points. Of the two ordinary points on each joined secant, double counts arise precisely at the three diagonals of a four-dense host quadrangle. Indeed intersecting secants of disjoint joined pairs must belong to the same host. A host with three dense points has no crossing of disjoint dense secants. An ordinary diagonal has multiplicity exactly two.

## Six points in a solid

Every six-point cap in a ternary solid spans vector rank four and has at least two planar four-sets. To see this directly, take its 4-by-6 point matrix. The two-dimensional dependence space has a 2-by-6 generator matrix. Each nonzero word has weight at least four by the cap condition. Let z count the zero columns and let t_1,...,t_4 count nonzero columns on the four projective rays of the column plane. Each t_i+z is at most two and the four t_i sum to 6-z. These inequalities force z=0, and the multiplicities are (2,2,2,0) or (2,2,1,1) up to order. There are respectively three or two projective dependence words of weight four, each with its own planar support.

A solid contains at most one actual host plane, since two planes in the solid share a line and a projective line contains at least two ordinary points. Together with uniqueness of the exceptional four-set, this proves that six dense points have exactly two planar four-sets. One is a host quadrangle and the other the unique exception. Seven dense points would yield at least fourteen incidences of a six-set with one of its planar four-sets. Each planar four-set belongs to three of the seven six-sets, so there would have to be at least five planar four-sets in that solid. This is impossible. When delta is at most two, even six is impossible.

If a six-rich solid exists, its two planar four-sets have two common points. Their joined edge belongs to a unique host. The exception has at most three joined edges, and for each its host and the exceptional plane span a unique solid. Therefore at most three solids are six-rich.

For geometric intuition, in a six-rich solid let P be its host quadrangle and a,b the two outside points. The line ab meets P at an ordinary point, so ab must be omitted. That ordinary point belongs to a secant pq of P; the four-set p,q,a,b is the exception. In particular two exterior points that project to the same direction modulo P use at least three omitted edges: ab itself and one from each remaining matching of p,q,a,b. Omission sets for different double fibres are disjoint because their exterior endpoints are disjoint. For a fixed P each fibre therefore has at most two points, and at most one fibre has two. Globally, a P with a double fibre is one of the hosts in a six-rich solid, so at most three hosts have any double fibre.

## Rank-five flats and the 37 pivot hosts

If a rank-five flat Y contains P, its quotient by P has four projective directions. This gives n at most 4+4+1=9, or 8 when no exceptional four-set exists. Suppose instead Y contains no four-dense nonpivot host. Then n^2-2d is at most the 121 points of Y, so n is at most 11.

If n=11, the joined dense secants together with their endpoints leave only 2d spare positions. If the pivot is in Y, the pivot and the 22 ordinary points on its lines to the eleven dense marks occupy 23 spare positions. The pivot lines are distinct by the cap property, and their ordinary points belong to pivot hosts. If the pivot is outside Y, every one of its 37 host planes must meet Y by the vector dimension formula. Their intersections with Y are pairwise disjoint, since any two pivot hosts share only the pivot. At most eleven meet Y at a dense mark. Each of the others must occupy a spare position, giving at least 26. Both cases contradict 2d at most eight.

For n=10 the spare count is 21+2d. An exterior pivot requires at least 27 spare positions, so d is at least three. Suppose the pivot lies inside and delta is at most two. The 10 dense points and the pivot form an eleven-set with no planar four-set. Four dense points would require an actual host, already excluded here. In a coplanar set containing the pivot and three dense points, any joined dense pair would meet the line from the pivot to the remaining dense point at an ordinary point of two different hosts. This would require all three dense pairs to be omitted. All 110 ordinary secant points of the eleven-set are therefore distinct and, with the eleven short points, cover the 121 points of Y. In particular Y contains no light or other short point. Any nonpivot host contains at most two of the ten dense points in Y: three would put its fourth short in Y and force a four-dense host.

Write a for the number of maxima among the ten. They have 90+3a incidences with nonpivot hosts in total. At least 45-d distinct pairs share such a host, so at most 45+3a+d nonpivot hosts meet the ten points. At least 27-3a-d of the 72 avoid them. Each must meet Y and can occupy only one of the at most 2d unused ordinary positions; each position accommodates just one host. Since a is at most five and d at most two, at least ten hosts compete for at most four positions. This proves the stronger bound at small defect.

## Hyperplanes and evaluation codes

For a hyperplane Y let p count its internal nonpivot hosts and b the four-dense ones. The general host bound gives p at most 17. The 72 nonpivot hosts cover the joined pairs of D in Y. A host that is not contained in Y can contain at most two of those dense points; an internal host with three contributes three pairs and a four-dense host contributes six. Hence

    binomial(n,2)-d <= 72+2p+3b.

If n is at least 18, every four-dense host in Y has a double projection fibre, since Y/P has only 13 projective directions for the other n-4 marks. Thus b is at most three, even when b=0. The right side is at most 115, while the left side is at least 149. For n=17 the same inequality requires at least nine internal four-dense hosts.

The 21 heavies span the entire seven-space because their 22 host planes cannot all lie in a hyperplane. Consequently their evaluation code has parameters [21,7], and the full dense evaluation code has parameters [26,7]. The first three generalized Hamming weights of the latter are at least (9,16,20), strengthened to (9,17,21) at delta at most two. These statements use the usual characterization of the r-th generalized Hamming weight as the length minus the largest number of columns in a codimension-r flat.

The heavy-only code has an additional local constraint. Every heavy mark belongs to at least four of the 22 all-heavy quadrangles. For an evaluation word with nonempty support S, every one of the all-heavy blocks through a point of S contains a second point of S. Otherwise three zero evaluations would span that host and force the fourth to vanish. These second points are distinct across the blocks, so |S| is at least five. At size five every point of S belongs to exactly four all-heavy blocks and each pair from S is on its own block with no third point of S. Two distinct size-five supports share at most two marks. Indeed if k were three or four, each common mark matches its 5-k other S-only neighbours bijectively with the 5-k points unique to the second support, using its four blocks. A given matched pair cannot be used by two common marks, since that would put three points of one support on one block. Therefore k(5-k) <= (5-k)^2. Proportional words always have the same support; nonproportional minimum words cannot have identical support since a linear combination could cancel one nonzero coordinate. Along with the flat bounds this gives (5,11,15) for the first three lower bounds of the heavy-only code, or (5,12,16) at small defect.

## Finite check of the local solid step

Run `node verify-six-point-solids.mjs` to reproduce the stored counts. Fix a projective basis in the solid, then test all 630 choices of two further points and all 7,140 choices of three. Of the 204 six-point caps, 156 have two planar four-sets and 48 have three. Exactly the first 156 admit the local nonpivot edge conditions at defect at most four; each has two possible host choices, requiring three omissions. All 712 seven-point caps fail. The 480 with five planar four-sets and the 232 with six are both included. These are labeled basis-normalized counts. The incidence and code arguments above do not depend on the enumeration. Realizability of the entire rank-seven histogram remains open.
