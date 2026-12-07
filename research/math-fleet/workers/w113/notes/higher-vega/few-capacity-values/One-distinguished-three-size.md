# Two ordinary fiber sizes and one freely weighted vertex

Choose any vertex of the original sixteen-site Vega graph of index three, or of the graph on the sixteen maximal Grötzsch independent signatures, with adjacency given by disjointness. Give that vertex arbitrary nonnegative capacity. Partition the other fifteen sites into two groups and prescribe one arbitrary nonnegative capacity per site in each group. Normalize the total capacity to one. There is a physical half of unordered edge mass at most **$1/50$**.

In particular, if a finite graph maps into either template and all fifteen ordinary fiber counts take at most two values, the graph contains a floor half spanning at most $n^2/50$ edges. Here empty fibers count as zero. For full support the result includes any three positive sizes with one of the three sizes occurring only once. Restriction to any prescribed group of zero capacity is included. The separate all-two-size theorem permits arbitrary empty fibers when there are at most two distinct positive counts.

## Finding the polygon of capacities

Let the three nonempty groups be $G_0,G_1,G_2$ with $G_0$ the distinguished singleton. Write $x_i$ for the per-site capacity in its group. The case of an empty ordinary group is obtained by splitting its nonempty counterpart into two groups of equal capacity. For each maximal independent set $I$ intersect the nonnegative orthant with the homogeneous halfspace
$$
\sum_i (2|G_i|-5|G_i\cap I|)x_i\ge0 .
$$
If any inequality fails, the weighted independence number exceeds $2/5$. The weighted independence bound gives a sparse half at once. A rational approximation by even blow-ups extends that result to arbitrary real weights. [Razborov, Theorem 3.6](https://doi.org/10.1070/SM9615)

The cone in three coordinates is pointed. Every extreme ray is the intersection of at least two linearly independent active row planes, including coordinate planes. Compute the cross product of each row pair in both possible orientations, retain only feasible nonzero directions, and divide by the greatest common divisor. Normalizing the resulting extreme rays gives the vertices of the capacity polygon. These exact integer operations also cover line segments and isolated points. Within each host, a simultaneous graph automorphism carries the distinguished site and the unordered partition of the rest to an equivalent choice.

## Exact quadratic tests on a triangle

At a vertex with integral capacities $v$ of sum $S$, an endpoint selector $Y$ is a vector of integers between zero and $2v$ with total $S$. Its actual half is $Y/(2S)$. An endpoint lottery uses positive integer weights $w_h$ of total $W$. Interpolate each selection with the same convex coefficients used for the normalized capacities. The test matrix
$$
Q_{ij}=4 W S_i S_j-25\sum_h w_hY_{ih}^{\mathsf T} A Y_{jh}
$$
represents the gap to $1/50$ after a positive rescaling. A nonnegative gap for the expected energy supplies at least one physical half with the asserted bound. Degree, energy and box comparisons in the checker use the actual graph.

Each point of a polygon lies in a triangle of its vertices, allowing zero barycentric coefficients. It suffices to check every triple of rays. On a two-ray face, nonnegative diagonal entries and either $Q_{ij}\ge0$ or $Q_{ij}^2\le Q_{ii}Q_{jj}$ are necessary and sufficient. On a three-ray simplex put the coefficients equal to $t,u,1-t-u$. The quadratic becomes
$$
 at^2+2btu+cu^2+2dt+2eu+f .
$$
After checking all three edges, a negative interior minimum would have a positive definite Hessian. A singular semidefinite stationary minimum also occurs on an edge, by following a null direction to the boundary. Write $D=ac-b^2$. For $a>0,D>0$, the unique stationary point has $t=(be-cd)/D$ and $u=(bd-ae)/D$. When this point is interior the checker tests the integer $fD+d(be-cd)+e(bd-ae)$. This completes the triangle test in exact arithmetic. The checker uses bounded integers for building physical greedy selections and BigInt for determinants and all final physical-corner quadratics.

The ordinary rule fills an independent set, then a disjoint independent set, then any residual mass at minimum current marginal cost. On the remaining polygons the certificate records either a fixed lottery, coning from a stated vertex to all opposite edges, or a bisection of a triangle side at its normalized midpoint. Eleven terminal triangles specify complete physical box corners directly, using the mask of fully occupied sites and the possible fractional pivot. The verifier reconstructs all opposite edges, both children of every bisection, and every box and half-mass condition.

| Host | Labelled choices | Inequivalent polygons | Ordinary single policy | Additional polygons | Direct physical-corner triangles |
| --- | ---: | ---: | ---: | ---: | ---: |
| Vega | 262,128 | 67,833 | 67,628 | 205 | 4 |
| Maximal signatures | 262,128 | 26,724 | 26,549 | 175 | 7 |

All 94,557 polygons were nonempty. Run `node verify-one-distinguished-three-size.mjs` in this directory to repeat the complete exact verification. The compact supplementary portfolio file is used on 380 polygons. The finite-graph conclusion follows by pulling the half through the homomorphism and rounding fractional vertices by equal-and-opposite transfers, as in the all-two-size proof.
