# Twelve planar sites on five distances

Any twelve-point planar set with at most five distinct distances realizes, up to permutations of sites and hues, the equality word

```
001122330114133123012311332021230342100343201201101101101102120111
```

in lexicographic upper-triangular order. In increasing order, its squared lengths are proportional to 1, 3, 4, 7, 9 and their multiplicities are 24, 15, 12, 12, 3. In particular, if thirteen sites have six distances and every multiplicity is at most fifteen, all twelve-site deletions still have six distances.

## A diameter-free large subset for even orders

For k≥3, any set of 2k distinct planar sites with at most k−1 distances contains k+1 sites avoiding its diameter. Specialize to k=6 for seven pins on at most four distances.

All diameter endpoints are strictly exposed hull vertices, since the closed diameter disk about a partner is strictly convex. Two disjoint diameter edges cross, so their four endpoints alternate in hull order. Suppose the diameter graph has independence number at most k.

For a forest, König's theorem supplies a matching of size k. If there is a cycle then its length is odd. For a cycle longer than three, fix an edge ab. The other edges incident respectively to a and b cross, so their far endpoints are in the same open half-plane of ab. The cycle path between those far endpoints toggles sides at every step, since its edges cross ab. Its length, the cycle length minus three, is even.

A chord of an odd cycle gives an even cycle. A vertex outside the cycle cannot be adjacent to two cycle vertices, since one of the two arcs together with these two new edges forms an even cycle. An edge disjoint from all cycle vertices would cross all of the odd number of cycle edges, impossible by the same side-toggle argument on a closed walk. Thus there is a cycle of c vertices, l leaves attached directly to it, and s isolated vertices. Write r for the number of cycle vertices with leaves. When l>0, take all leaves and isolated vertices, followed by alternate vertices on each remaining cycle path. These form an independent set of size at least s+l+(c−r)/2=k+(s+l−r)/2. The hypothesis forces s=0, r=l, and every residual path has even order. Match each leaf with its neighbor and match consecutive vertices on each even path. When l=0 the independence number is (c−1)/2+s=k+(s−1)/2. Since c is odd this forces s=1.

In the exceptional odd-cycle case, each k-subset of its 2k−1 vertices contains a diameter, for otherwise add the isolated site. The [odd regularity theorem](../OddDiameterRegular.lean) makes these vertices a regular (2k−1)-gon under the k−1 distance budget. A new point distinct from its center sees at least k distinct distances to the vertices since each of its concentric circles meets the circumcircle at most twice. At the center the circumradius differs from all chords. A radius-length chord would give a root z of odd order with z²−z+1=0 and hence z³=−1, which is impossible.

In the perfect-matching case all 2k sites are strictly exposed. Label them counterclockwise p_i, indices modulo 2k. Every matching edge crosses each other matching edge, so its endpoints are p_i and p_{i+k}. For the hull side (p_j,p_{j+1}) consider the affine difference of the squared distances to its two ends. At p_{j+k} the sign is weakly that of p_{j+1} and at p_{j+k+1} weakly that of p_j, by the matching diameters. Its bisector crosses the original side internally. By convexity its unique other intersection with the polygon boundary is on the opposite closed side [p_{j+k},p_{j+k+1}]. A line crossing the interior of one side transversely cannot contain another side of a convex polygon. It follows that the distances from p_i to p_{i+1},…,p_{i+k−1} increase strictly and the final comparison to p_{i+k} is weak. Indeed for any of the earlier side comparisons, p_i lies strictly inside the boundary arc from p_{j+k+1} through p_j, with the sign of p_j. Only the final comparison can put it at the opposite bisector intersection. At most k−1 distances force the final comparison to be equal for every i. Thus (p_0,p_{k−1}) and (p_k,p_{2k−1}) are diameters with nonalternating endpoints. This contradiction gives the claimed subset.

## The signed extension proof

The [complete four-to-seven-site lower reduction](../seven-root-direct) puts the seven captured vertices into one of 36 words by injecting and relabeling the sites and positive squared lengths. Fewer than four local hues are covered by allowing unused, distinct positive palette entries. In a full configuration on fewer than five hues one likewise adds unused entries for the full five-slot assignment. Seven collinear pins would already realize six distances. Hence different further sites have different seven-spoke codes, since two such sites would put all equidistant pins on a perpendicular bisector.

The checker transports every signed subword injectively, verifies every edge, and enumerates all five remaining vertices in increasing spoke-code order. The signed identities and their Gram interpretation are in the [earlier seven-star packet](../seven-star-direct). No upper bound on multiplicities is used during this computation.

| Quantity | Count |
| --- | ---: |
| Seven-pin roots | 36 |
| Raw one-site extensions | 2,812,500 |
| Signed partial assignments tested | 97,642 |
| Surviving one-site extensions | 249 |
| Unordered pairs of distinct survivors | 1,343 |
| Choices of joining hue | 6,715 |
| Signed pair exclusions from 397 existing identities | 6,115 |
| Complete states with 0,1,2,3,4,5 further sites | 36, 249, 600, 1,183, 2,639, 6,186 |
| Full states containing an excluded five-site word | 6,135 |
| Full states explicitly isomorphic to the displayed twelve-site word | 51 |

Run `node twelve-five/classify.mjs .` from the parent directory. Providing a second argument writes every pair or terminal certificate as a literal pair of site and hue injections. In those files each line is a slash-delimited tuple of unsigned base-36 numbers. Each injection is stored as little-endian base-16 digits.

## Metric realization

The four independent [rhombus polarization equations](../twelve-thirteen-rhombus-spaces.json) for order 12, word index 4 determine all five squared lengths up to one scale. A rhombus is detected whenever four distinct vertices a,b,c,d have ac=ad=bc=bd. Its opposite endpoint vectors satisfy a+b=c+d. The signed sum of their four squared distances evaluated at x is independent of x, producing the recorded integer equations. The [axial realization](../all-twelve-thirteen-metric-profiles.json) supplies a positive solution with squared lengths 1,3,4,7,9 and a concrete configuration. The normalized full distance matrix specifies a planar configuration up to isometry, by polarization at a fixed vertex.

The new upper classification has an exact integer replay. Native Lean certification of the new even geometric reduction and twelve-site assembly is pending.
