# Joint length cones for ten endpoints of five opposite diameters

Index the ten distinct diameter endpoints counterclockwise, with five opposite pairs at distance \(D\). Write the eight positive lengths as \(d_1<\cdots<d_8=D\). The checker treats ordinary-length gaps and squared-length gaps as separate positive vectors.

## Convex and perimeter inequalities

Every triple is a strict triangle. The two diagonals of a convex quadrilateral meet in its interior, so their sum exceeds either sum of opposite sides. Every inscribed convex subpolygon with boundary edges \(e\) satisfies
\[
7\sum_e d_e < 22D.
\]
Indeed the variation of an orthogonal projection around a convex polygon equals twice its width in that direction. Integrating an individual side's absolute projection over directions from zero to \(\pi\) gives twice its length. Thus perimeter is the integral of widths, each at most \(D\), and \(\pi<22/7\). The program uses every inscribed polygon with at least four marked vertices.

For weights \(w_i\) summing to zero, ordinary Euclidean distance has \(-\sum_{i<j}w_iw_jd_{ij}>0\) unless all weights are zero. On a line the expression equals the sum of the consecutive gaps multiplied by the squares of the prefix weight sums, with points in increasing coordinate order. Almost all line projections have distinct coordinates. Integrating the one-dimensional strict inequality proves the planar version.

For squared lengths the same expression is exactly \(\|\sum_i w_iP_i\|^2\). It is strictly positive if the positive and negative weights occupy disjoint contiguous hull arcs, because the two convex hulls are disjoint. The tested weights are all permutations of \((-2,1,1)\), \((-3,1,1,1)\), and \((1,1,-1,-1)\).

For the oriented diameter segments \(v_i=P_{i+5}-P_i\), with indices modulo ten, twice \(v_i\cdot v_j\) is
\[
 d_{i+5,j}^2+d_{i,j+5}^2-d_{ij}^2-d_{i+5,j+5}^2.
\]
These values strictly decrease along the four following diameter directions in angular order, as in the existing opposite-diameter direction checker.

If every boundary edge of a \(k\)-gon has rank at least \(j\), then \(49k^2 d_j^2<484D^2\). Using the largest such \(k=k_j\) proved from the current edge domains gives
\[
 d_j\ge \max(1,7k_j/22)\,d_j^2/D.
\]
Substituting this lower bound into each polygonal perimeter produces further homogeneous linear inequalities in the squared palette. Together these bounds prevent an arbitrary common shift of all the squared lengths from automatically satisfying the negative-type tests.

For every marked subset of size \(m\) and diameter \(d\), the checker also imposes \(3\sum_{i<j}d_{ij}^2<m^2d^2\). A minimum enclosing circle either has two antipodal supporting sites or three supporting sites forming an acute or right triangle. In the latter case its largest angle is between 60 and 90 degrees, so its longest side is at least \(\sqrt3\) times the circumradius. Thus its radius is at most \(d/\sqrt3\). Relative to its center \(c\), the identity \(\sum_{i<j}d_{ij}^2=m\sum_i\|P_i-c\|^2-\|\sum_i(P_i-c)\|^2\) proves the stated inequality. Equality would require every marked site on the enclosing circle and three equilateral supporting sites of side equal to the diameter. A fourth distinct point on that circle is farther than the diameter from one of the three. The bound is therefore strict for each tested subset of at least four sites. The upper radius uses the largest possible edge rank within the subset itself.

## Exact feasibility

In a partially assigned linear form, an edge with positive coefficient takes its largest possible rank, one with negative coefficient takes its smallest. This only increases the form on any positive gap vector. An infeasible relaxed system therefore excludes all full words extending the domains.

The solver maximizes a common margin \(s\in[0,1]\), with \(a\cdot x\ge s\) for a strict row and \(a\cdot x\ge0\) for a weak one. Each gap must also be at least \(s\). The origin is the initial feasible simplex basis. A positive optimum is equivalent by scaling to a strictly positive solution of the homogeneous constraints. The simplex uses exact integer determinant pivots with Bland's tie-breaking rule. For a zero optimum it extracts nonnegative integer weights from the reduced costs and verifies that their corresponding inequalities sum to a nonpositive coefficient vector with positive weight on a strict row. A pivot cap can only leave a node open.

The solver is `strict-gap-cone.cjs`. The geometric constraints are in `convex-length-cones.cjs`. Its CLI accepts the 45 ranks in increasing lexicographic endpoint-pair order. A directly checked positive-integer witness permits reuse at later nodes. The comparison in that cache is used only when an explicit bound keeps all dot products exact.

The endpoint solver additionally rejects any fully assigned five- or six-vertex equality pattern with at most six distances which is absent from the corresponding complete planar catalogue. The same lookup propagates partial edge domains when at most 48 assignments (five points) or 24 assignments (six points) remain. Assignments using more than six lengths always pass this particular test. The precomputed canonical keys in `small-rank-catalogues.json` are generated by `small-rank-catalogues.cjs` from the 922 five-site records and 20,229 six-site records in the pinned `seven-distances/certificates/L5.json` and `L6.json`. Their source commit is `8c970143bd3ad3daa185e199a86cc5b365028025` in `alonamit1729/planar-distance-sets`. For each query the key takes the least normalized equality word over all permutations of its vertices. All its digits are at most five and the largest code is below 7¹⁵, hence exactly representable as an integer. The table gives necessary conditions under every isometry and permutation of the distance names.

For each rank node with at least 23 fixed endpoint edges, the current checker also imposes joint feasibility of the known triangle angles. The angle sums, supplements and equal-length identifications give exact affine relations in units of a straight angle. After rational row reduction, every surviving free angle is positive. Every original angle and its supplement is positive, and every required strict angular order has positive difference. These inequalities are homogenized with a positive straight-angle variable and passed to the same exact cone solver. The solver may retain an overestimate on a pivot cap. A returned infeasibility certificate excludes the rank node. The optional joint-cone argument of `convex-angle-order.js` and `convex-angle-linear.js` preserves the existing default behavior of other callers. A comparison on 537 admissible frontier domains found seven additional exclusions by the joint angle inequalities, alongside two already visible to the separate linear angle test.
