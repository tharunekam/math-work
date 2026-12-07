# Two sharp degree bounds and their unique equality graphs

For a finite triangle-free graph containing any eleven marked Grötzsch vertices, two opposite occupied directions imply \(\delta/n\le19/56\). Three consecutive occupied directions imply \(\delta/n\le20/59\). Both bounds are attained. In either case the entire equality graph is unique up to relabeling, reflection of the marking and uniform integer blow-up.

| Directions | Tight profile masks in class order | Primitive class sizes |
|---|---|---|
| Opposite pair | 165, 297, 330, 417, 532, 594, 660, 676, 992, 1029, 1033, 1034, 1042, 1044 | 5, 3, 7, 3, 2, 6, 3, 2, 6, 2, 6, 3, 3, 5 |
| Consecutive triple | 165, 297, 330, 417, 532, 594, 660, 676, 834, 992, 1029, 1033, 1034, 1042, 1044 | 6, 3, 7, 3, 2, 6, 3, 2, 1, 6, 1, 7, 3, 3, 6 |

The edge rule is identical in the two rows. Join all disjoint masks except \(\{532,1034\}\). Each listed class is independent. All prescribed joins are complete. The first graph has 14 classes, 32 class edges and 56 vertices of degree 19. The second has 15 classes, 36 class edges and 59 vertices of degree 20.

## Deriving all adjacencies from equality

The universal soft-witness trees in [Witness-neighbor-restrictions.md](Witness-neighbor-restrictions.md) establish both upper bounds. On every maximizing leaf, all soft profiles in the given directions have strictly positive loss. The direction representatives must consequently have the specified hard profiles at equality. Repeat the same witness-neighbor test with all four actual marked neighbors of each hard representative. Each hard tree needs just two binary questions and three leaves. Its two maximizing leaves are interchanged by the reflection \(i\mapsto2-i\bmod5\) on both pentagon orbits, fixing the apex.

At either maximizing leaf all row multipliers are positive. Every occupied profile is tight, and the mark, witness and answered-yes union rows must attain their respective degree bounds. On the tight columns the resulting integer matrix is square. Using the doubled row coefficients from the earlier tree, its absolute determinant is 155,648 for the opposite pair and 327,680 for the consecutive triple. Solving gives exactly the listed positive integer class ratios. Their entries have greatest common divisor one, so the total order is divisible by 56 or 59.

Every class except 532 and 1034 has total admissible disjoint-neighbor capacity exactly equal to the required minimum degree. All disjoint class pairs meeting one of these saturated classes are therefore complete. Classes 532 and 1034 both see the nonempty saturated class 417 in full, so triangle-freeness forbids every edge between them. The adjacency list is now forced. Conversely, the complete blow-ups listed above realize every marked profile literally, contain no triangle, and give every vertex the claimed regular degree.

## Sparse-half minima

The normalized minimum unordered half energy of the 56-vertex model is \(27/1568\), or 54 edges at basic scale. Its four minimizing endpoint vectors lie on two disjoint closed line segments which form the complete real minimizing locus. The 59-vertex model has continuous half mass \(59/2\), and normalized minimum \(63/3481\). Its eight minimizing vertices and eight maximal segments form two disjoint four-edge cycles. There is no two-dimensional face of minimizing halves.

For each model, enumerate the full classes and an outside pivot. Its fractional occupancy is fixed by the half-mass equation. Identifying coincident vectors gives 17,902 and 44,954 distinct endpoints respectively. Any feasible real half can move to an endpoint of no greater cost by transferring mass between two fractional coordinates, preserving their sum. The objective on this segment is affine for a nonedge, strictly concave for an edge. At a minimizer the fractional classes therefore form an independent set. On the smallest box-and-mass face of the minimizer the energy is then affine, so its free-coordinate derivatives must all agree and the full face minimizes. All its vertices are among the minimizing endpoints. Conversely the face of each subset of minimizing endpoints can be tested by checking independence of its free classes and equality of their marginal contributions from the fixed full classes. Testing all such subsets gives the asserted components. The full incidence lists, coordinates and scaled integer energies are in the machine-readable output.

Run `node verify-hard-boundary-models.mjs`. It reruns the original soft-witness certificate and verifies the hard trees, exact determinants, all realization conditions, the regular degrees and triangle constraints, the marked reflection and all feasible endpoint vectors. The inputs and complete expected verdict are `hard-boundary-trees.json` and `hard-boundary-models.json`.
