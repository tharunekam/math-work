# Five-plane components and a stronger weight-square bound

For any weight-twelve short \(z\) in the regular ternary construction,
\[
                    \sum_{y\ne z} w_y^2\le 540 .
\]
The sum is over the other 111 shorts; their weights sum to 96. This strengthens the earlier bound of 550 by using the ambient solids occupied by the degree-four components. The argument is independent of the placement of \(z\). [Tangent graph, notation and incidence identity](MAXIMAL-TANGENT-GRAPH.md)

Write \(c\) for the number of isolated five-vertex complete components of the tangent graph, \(\delta=288-2L\) for its total degree deficit, \(D\) for the number of disjoint projected plane pairs, and \(S=\sum_{y\ne z}w_y^2\). The preceding count gives
\[
             2D+9S+3\delta=4968,\qquad \delta\ge6.
\]
Both \(\delta\) and \(S\) are even.

## Number of isolated components

Write \(n\) for the number of defective vertices and \(m\) for the number of degree-four vertices outside the isolated complete components. The preceding neighborhood argument partitions these latter vertices into clique classes of size one, two, or three. A class of size \(j\) has a common set of \(5-j\) defective neighbors, and distinct classes share at most one defective neighbor. Counting edges from these vertices into the defective set gives
\[
 5c+m+n=72,\qquad 2m+\delta\le4n,\qquad n\le\delta.
\]
In particular \(2c+\delta\ge29\). This quantity is even. In fact \(2c+\delta\ge32\).

Suppose \(2c+\delta=30\). The three inequalities give either \(n=\delta\), or \(n+1=\delta\) and \(2m+\delta=4n\). In the latter case exactly one defective vertex has degree two and the others have degree three. The equality requires every mixed normal vertex to have exactly two defective neighbors and all defective degrees to go into mixed vertices. Such vertices occur only in three-vertex classes, so every defective degree is a multiple of three. This excludes the latter case.

If \(n=\delta\), every defective vertex has degree three. Each mixed class of size three exhausts its two defective neighbors; remove these disjoint configurations. Among the remaining classes let \(a,b\) count those of sizes one and two, and let \(e\) count edges joining two defective vertices. Comparing the total defective degree with twice the mixed normal population yields \(a+b+e=3\). If \(r\) defective vertices remain, \(4a+6b+2e=3r\). The nonnegative possibilities and their obstructions are as follows.

| \((a,b,e,r)\) | Obstruction |
| --- | --- |
| \((3,0,0,4)\) | Each of three classes would use all four remaining defects. Their intersections have size four. |
| \((0,3,0,6)\) | Each defective degree would be a sum of contributions of size two. |
| \((1,1,1,4)\) | One class uses four defects and one uses three; their intersection has size three. |
| \((0,0,3,2)\) | A simple graph on two vertices has at most one edge. |

This proves the strengthened population bound.

## Intersections between five-plane components

The five projected planes in such a component span a projective solid (a three-dimensional projective subspace). Two adjacent planes span a solid. Each of the other three planes contains two different lines in that solid and is therefore contained in it as well. Each plane has one marked point on each of its four shared tangents. A marked point appears on exactly two planes of the component, so there are ten marked points. Each intersection of three planes is ordinary and already exhausts the three planes permitted at that point. An ordinary point lying on precisely two planes of the component would be one of the three ordinary points of their shared tangent. The three further planes meet this tangent in three distinct ordinary points, occupying all three. Thus every ordinary point appearing in a component lies on either one or three of its planes.

Summing \(d_P=3(23-W_P)\) over its five planes gives \(345-6\sum w_y\), where the inner sum runs over its ten marked points. This is a nonnegative odd multiple of three and hence at least three. Each complete component therefore has at least three disjoint incidences to planes outside it.

Two different component solids meet either in a plane or in a line. They cannot coincide, since all planes in a common solid meet in at least a line. When the solids meet in a plane, every pair of component planes meets: their intersections with the common plane contain lines, which meet there.

When their solids meet in a line \(E\), at least 16 of the 25 cross pairs are disjoint. If both components had a selected plane containing \(E\), those two planes would be neighbors. Thus in at least one component all five planes meet \(E\) in one point each. At a point used three times by this component, the other component has no available incidence. A point used twice is marked and is used at most twice by the other component. A point used once is ordinary, and the other component can use it at most once, since multiplicity two would require a marked point and multiplicity three would exhaust the ambient degree. The five incidences on the line therefore produce at most nine intersecting cross pairs: two pairs of incidences at twice-used points can contribute at most eight, and the remaining single incidence contributes at most one. This proves the bound.

Let \(b\) count pairs of component solids meeting in a line. Then \(16b\le D\); if \(b=0\), every disjoint couple involves at most one plane in a complete component and \(3c\le D\).

## Dual lines

Under projective duality each component solid gives a line in \(\mathrm{PG}(5,3)\). Two dual lines meet exactly when the solids meet in a plane. At most seven of these dual lines pass through a common point. Otherwise the common primal hyperplane would contain eight components, whose forty planes have 360 ordinary incidences. Ordinary points have degree three, so at least 120 distinct ordinary points would be required, in addition to ten marked points from one component. The hyperplane has only 121 projective points.

At most three dual lines lie in any dual plane. The corresponding solids contain one common primal plane. Each of the five planes per component meets that fixed plane in at least a line, containing at least two ordinary points since there are at most two quadrangle points on a line. With four components this would require at least forty ordinary incidences on the 13 points of that plane, although their total ordinary capacity is at most 39.

A family of pairwise intersecting projective lines is coplanar or concurrent. Deleting one endpoint of each of the \(b\) exceptional pairs produces such a family, hence \(c\le7+b\). Moreover \(b=1\) implies \(c\le4\). Indeed, all other dual lines must be transversals to the two skew lines and must meet each other. Intersecting transversals share their endpoint on one of the two skew lines. With at least three pairwise intersecting transversals all share their endpoint on the same skew line: their ordered pairs of endpoints agree in a coordinate, and two differing second coordinates force any third pair to share the first. The transversals and the opposite skew line lie in one dual plane, so there can be at most two transversals.

Combining \(32\le 2c+\delta\), \(16b\le D\), \(c\le7+b\), the alternatives for \(b=0,1\), and \(2D+9S+3\delta=4968\) gives \(S\le540\). The Lean module checks this final integer implication, the weaker 542 bound without the strengthened population residue, and the four possibilities in the exceptional residue calculation. [Lean deductions](MaximalTangentSolids.lean) · [Fresh kernel receipt](maximal-tangent-solids-kernel.log)
