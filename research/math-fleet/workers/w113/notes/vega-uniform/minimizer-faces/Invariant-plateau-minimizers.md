# All real minimizing halves on the beginning of the invariant equality line

Let \(\theta=(\sqrt{29}-5)/4\). In the original FlatVega vertex order take per-vertex capacities \(a=t/10,\ b=(1-t)/10,\ c=1/10,\ d=1/8\) on the four registered orbits. Use coordinates \(x_i=40s_i\) for a selected half. Their sum is 20 and their capacities on these orbits are \(4t,4-4t,4,5\). The unordered physical energy is \(\sum_{\{i,j\}\in E}x_ix_j/1600\).

| Parameter | Minimum times 1600 | Distinct minimizing endpoints | Straight sides | Connected components |
| --- | --- | ---: | ---: | --- |
| \(t=0\) | 30 | 12 | 8 | Four closed intervals and one four-edge circle |
| \(0<t<\theta\) | 30 | 12 | 8 | Four closed intervals and one four-edge circle |
| \(t=\theta\) | 30 | 28 | 24 | Four closed intervals and five four-edge circles |
| \(\theta<t\le1/10\) | \(34-40t-16t^2\) | 16 | 16 | Four four-edge circles |

Every component in a row is disjoint from every other component. Each circle consists of four straight sides in a three-dimensional simplex. Its four vertices are affinely independent in the physical coordinate space. At the switch both families coexist, with disjoint vertex sets.

## Four intervals and one circle for \(0\le t\le\theta\)

In each row set the vertices of \(F\) to capacity and set all unlisted coordinates to zero. Share mass 6 between the two free vertices. Either free coordinate ranges over \([2+4t,4-4t]\). Each interval has physical \(\ell^1\) length \((1-4t)/10\).

| Full mask | Full vertices \(F\) | Free vertices |
| ---: | --- | --- |
| 300 | 2, 3, 5, 8 | 7, 10 |
| 579 | 0, 1, 6, 9 | 7, 10 |
| 3392 | 6, 8, 10, 11 | 1, 2 |
| 4768 | 5, 7, 9, 12 | 1, 2 |

Every full set here is independent. The two free vertices are nonadjacent and each has full-neighbor mass 5, giving energy numerator \(6\cdot5=30\). At zero the four zero-capacity vertices disappear from any full-mask description. The physical masks become \(292,578,1344,672\) in the table's order. The 192 achieving mask-and-pivot labels at zero represent twelve distinct physical endpoints.

For the separate circle take \(x_4=4\), \(x_j=5-y_j\) on \(D=\{5,6,8,9\}\), and zero elsewhere. The nonnegative deficits have sum 4. The exact energy numerator on this tetrahedron is
\[
 30+y_5y_6+y_8y_9.
\]
The four sides consist of the distributions for which \(y_5y_6=y_8y_9=0\). Each vertex concentrates the entire deficit at one vertex of \(D\). Each side has physical \(\ell^1\) length \(1/5\).

## Four circles for \(\theta\le t\le1/10\)

In each row set \(F\) to capacity, distribute \(r=2-8t\) among the four listed vertices, and set all other coordinates to zero. Write \(z_i\) for the amount at each listed vertex. For both pairs in the last column require \(z_i z_j=0\).

| Full mask | Full vertices \(F\) | Vertices sharing \(r\) | Pairs of incompatible positive coordinates |
| ---: | --- | --- | --- |
| 3417 | 0, 3, 4, 6, 8, 10, 11 | 1, 2, 5, 9 | (1,5), (2,9) |
| 4793 | 0, 3, 4, 5, 7, 9, 12 | 1, 2, 6, 8 | (1,8), (2,6) |
| 6460 | 2, 3, 4, 5, 8, 11, 12 | 6, 7, 9, 10 | (6,7), (9,10) |
| 6739 | 0, 1, 4, 6, 9, 11, 12 | 5, 7, 8, 10 | (5,10), (7,8) |

For each row the energy on \(F\) is \(16+24t+16t^2\). Each free vertex has full-neighbor mass \(9+4t\), and each has capacity greater than \(r\). The exact energy numerator on this tetrahedron is consequently
\[
 16+24t+16t^2+(2-8t)(9+4t)+z_i z_j+z_k z_l
 =34-40t-16t^2+z_i z_j+z_k z_l .
\]
The four extrema have the whole residual at a single vertex. Joining every pair of compatible extrema gives a four-edge circle with physical \(\ell^1\) side length \(r/20=(1-4t)/10\).

## Why these lists exhaust the real halves

Let \(I\) be the positive-capacity coordinates strictly between their bounds at a minimizing half, and \(F\) its positive full coordinates. For any \(i,j\in I\) a small two-sided mass transfer changes the unordered numerator by \(\delta(d_i-d_j)-{\bf1}_{i\sim j}\delta^2\), where \(d_i\) is the selected neighbor mass. It follows that \(I\) is independent and its elements have a common full-neighbor mass. The energy is constant on the entire closed box face containing the half in its relative interior. Its vertices therefore minimize. Every vertex of the box intersected with the sum hyperplane has at most one fractional coordinate.

The checker enumerates all 53,248 full-mask and pivot labels separately on each of the five closed-point or open-interval cases used in the output. It intersects the two affine feasibility bounds with the actual parameter interval and locates all zeros of the quadratic objective difference. It uses exact signs in \(\mathbb Q(\sqrt{29})\) at the switch, rational critical points for quadratic differences, and checks feasibility-boundary ties. It also checks that two distinct moving endpoints never coincide internally. This gives 12 endpoint functions before the switch and 16 after it. At \(\theta\) there are exactly 28 distinct endpoints.

For every pair of these endpoints the checker expands the original 28-edge objective at their midpoint on the whole parameter range. A minimizing midpoint implies that the whole joining segment minimizes, since a quadratic in the mixing parameter then takes the same value at zero, one half and one. No extra isolated midpoint contact occurs inside either open parameter range. The graph of minimizing endpoint pairs has no triangle in any case. A minimizing face of dimension at least two would have three vertices whose pairwise midpoints all minimize. Every verified side has precisely two fractional coordinates in its relative interior, and its full/free mask occurs just once. This proves that the listed embedded intervals and circles exhaust the full real minimizing locus.

A separate stationary-face enumeration at \(0,1/20,\theta,49/500,1/10\) reconstructs every physical full/free label using the free-set independence and common-neighbor test. It agrees with the parameter-wide endpoint-pair proof in all five cases. The complete output identifies every endpoint and its incident sides. Run `node classify_plateau_faces.mjs` beside the recorded output to reproduce it from the SHA-bound original Lean adjacency.
