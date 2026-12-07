# A pentahedron and its ten companions occupy at least 69 points

In a hypothetical 133-point geometry with every noncollinear triple generating a 13-point plane, five original planes forming a pentahedron and their ten previously identified companion planes have union of size at least **69**. All mixtures of the two STS(13) types are covered. The [65-point argument](pentahedron-triangle-equality.md) leaves at least 21 points outside the 45-point union of the five originals. Here the cases of 21, 22 and 23 exterior points are excluded.

## Companion memberships

The ten companions $H(ij)$ are the edges of an abstract complete graph on the five original plane indices. Every exterior point belongs to one or more companions; its set of labels is a clique of the line graph of this complete graph. Disjoint graph edges give companions that already intersect in an original physical line. Two adjacent graph edges give companion planes with a known common core point. They share either zero or two further exterior points.

A point in three companions therefore has either a graph triangle or a three-edge star as its labels. A point in four has a four-edge star. There are no larger memberships. A graph triangle of labels occurs zero or two times: if one point has those three labels, the line joining it to the complementary core edge supplies the other point in all three. That triangle is already a maximal clique. Each specific three-star or four-star support can occur at most once. Otherwise two common points would lie on a line with two different complementary core points.

Write $n_j$ for the number of exterior points in $j$ companions. An exterior four-star comes with six distinct double-membership points, one for each pair of its four companions. To see this, join the star point to the common core point of that pair. Its third point lies in both companions. It cannot lie in a third companion of the same star: that would put two different core points on the same line. If its labels instead contained a graph triangle, the four-star point would have to share those three labels, also impossible. Its support is therefore exactly the chosen pair. Distinct four-stars have different centers and require disjoint collections of such two-label supports. This proves $n_2\ge6n_4$.

Each companion contains exactly six exterior points. If $M$ counts the adjacent companion pairs missing an exterior intersection, then
$$
\sum_j jn_j=60,\qquad \sum_j {j\choose 2}n_j=60-2M.
$$

For 21 exterior points these identities and the four-star bound leave only $(n_1,n_2,n_3,n_4)=(1,1,19,0)$. At the center of the unique two-label support, label the four possible three-stars by their omitted neighbor. Record four bits for the presence of those supports. In each pair of incident companions, the parity of the contribution from the three-stars is the sum of the other two bits. Triangle supports contribute an even number, and each pair's total exterior occupancy is even. Exactly one of the six pairs would therefore have odd three-star contribution. Among four bits, the number of unequal pairs is zero, three or four. Taking complementary pairs of indices permutes those six pairs. This excludes the remaining profile.

## A restriction at every original plane index

At every original index $i$, at least one of the following holds.

* A pair among its four incident companions shares only its original core point.
* An exterior point lies in at least three of these four companions.

If both alternatives fail, the six pairs of companions have six disjoint pairs of shared exterior points. These twelve points fill all six exterior positions in each of the four companions. The five original planes, together with these four companions, are precisely the 57-point configuration extracted from the [twenty-triangle certificate](pentahedron-triangle-equality.md). Replaying its 534 implications uses only these nine plane point sets and their 36 compulsory lines. Each implication still recovers an outside point and a noncollinear triple in a prescribed plane. The four-companion incompatibility from the same certificate applies without referring to the six other companions.

## Enumeration at 22 and 23 exterior points

For each possible vector $(n_1,n_2,n_3,n_4)$, the [incidence enumerator](pentahedron-exterior-supports.cjs) selects the four-star centers and the three-star omissions at each remaining center. A four-star exhausts its center's allowable three-star choices. The other triple supports are paired graph triangles. For each adjacent companion pair, the chosen stars and triangles have contributed zero, one or two exterior points. A contribution of one forces one exact two-label point. A contribution of zero allows either a missing pair or two points with exactly that pair of labels. Any remaining positions on a companion must be singleton labels. Checking all ten row sums completes the membership list. Permuting the five original indices gives the listed orbits.

| Exterior points | Incidence lists | Orbits | Lists after the 57-point condition |
|---:|---:|---:|---:|
| 21 | 0 | 0 | 0 |
| 22 | 90 | 2, of sizes 30 and 60 | 0 |
| 23 | 20 | 1, of size 20 | 20 |

At 22 points both orbits have paired triangle or two-companion memberships and no three- or four-star. They have two and three missing pairs respectively. The five original vertices would each require a distinct missing pair, contradicting the 57-point restriction.

At 23 points the single orbit has profile $(3,3,17,0)$. Relative to the former twenty-star layout, three star points lose their membership in one companion, and that companion gets three new singleton points. The remaining incidences are determined. The [second geometry generator](pentahedron-exterior-geometry.cjs) constructs the actual 68-point incidence structure and every admissible local STS(13) table on the companions used for the final exclusion.

Number graph edges lexicographically starting at zero. Each of companions 4, 5 and 7 has 26 possible local tables. For each companion, twenty of its tables cannot coexist with any table on one other specified companion. This uses $3\cdot20\cdot26=1560$ certified three-point seeds. The six remaining choices at each of the three companions give 216 combinations, all excluded by further explicit seeds. The [11.6 KB certificate](pentahedron-68-point-exclusion.json) contains the table indices and seed point labels. Its [verifier](pentahedron-sixtynine.cjs) regenerates the geometry, checks every supporting product and verifies the contradictions under ordinary known-product closure.

Run `node pentahedron-sixtynine.cjs` together with the two previous 65-point tests. The conditional lower bound concerns configurations containing a pentahedron.
