# The three equality graphs at 10/29, 11/32 and 12/35

Let an \(n\)-vertex triangle-free graph carry the original eleven Grötzsch marks. Use the global minimum degree \(\delta\). The three equality conditions below determine the whole graph, including every allowed edge, and determine the minimum edge density of a continuous half. A continuous half chooses a real fraction of each class, of total mass one half.

| Degree and direction hypothesis | Number of classes | Edges of the class graph | Basic class-size total | Exact minimum half energy | Minimizing endpoint vectors |
|---|---:|---:|---:|---:|---:|
| \(29\delta=10n\), with the marks alone | 11 | 20 | 29 | \(15/841\) | 10 |
| \(32\delta=11n\), with at least one paired direction occupied | 12 | 24 | 32 | \(17/1024\) | 4 |
| \(35\delta=12n\), with at least two adjacent paired directions occupied | 13 | 28 | 35 | \(22/1225\) | 16 |

For each row, the class graph has as vertices the tight profile masks and as edges the pairs of disjoint masks. Its basic integer weights are given in `direction-equality.json`. The only possible finite graph is a complete blow-up with these sizes times a positive integer. Conversely each indicated blow-up is triangle-free and has the specified degree, marked graph, and occupied directions.

## Why the complete blow-up is forced

Use the corresponding dual in `Exceptional-directions.md`. At \(K\delta=Mn\), every positive-mass profile must have score \(M\). The tight list is exactly the eleven neighborhoods of the marks together with \(H_0\) in the second row, and with \(H_0,H_1\) in the third. Every soft profile has positive deficit. In particular the direction witnesses are hard at equality.

Every coefficient of the degree sum in these three cases is positive. Hence each row of the availability matrix has weight exactly \(\delta\). The matrix on the tight profiles is square with determinant \(10,11,12\), respectively, in the row and column orders provided by the verifier. The unique class-size solutions are \(n/K\) times the stored integer vectors. Their coordinates have greatest common divisor one, forcing \(K\mid n\).

A pair of vertices in intersecting profiles cannot be an edge. All tight profiles are nonempty, so every class is independent. For every class the combined size of the disjoint classes equals \(\delta\), by a direct sum with the unique class sizes. Each of its vertices must therefore have every available neighbor. Conversely all three disjointness graphs are triangle-free, and their eleven marked neighborhood types realize the original twenty edges. A vertex in each indicated hard class has exactly the prescribed marked profile. This constructs equality examples at every admissible order.

## The four real halves at 11/32

In ascending profile order the twelve masks are \(165,297,330,417,594,660,992,1029,1033,1034,1042,1044\). Their basic integer sizes are \(3,3,3,1,4,3,4,2,2,3,1,3\). The four minimizing halves are two complementary pairs. Two representatives are
\[
\{165,297,417,660,992,1029\},
\qquad
\{165,297,330,417,992,1033\}.
\]
Each set takes its indicated classes in full. Each has total 16 and induces 17 edges at the basic scale. Thus in an \(n=32k\) equality graph these four actual half-sets attain exactly \(17k^2\) edges. They are the only real-valued choices attaining the minimum at the level of class mass.

For the numerical check, traverse every full-class mask and outside pivot. Use doubled class masses \(y_i\), put zero outside the mask and pivot, and determine the pivot from \(\sum y_i=K\). The exact normalized edge energy is \(\sum_{ij\in E} y_i y_j/(4K^2)\). After identifying coincident vertices there are 2,660, 3,674, and 10,722 candidates. The three integer minima are respectively 60, 68, 88.

An arbitrary real selector can be reduced to one of these endpoints: transfer mass between two coordinates which are both strictly between zero and capacity. Its edge energy on that line is affine when the two vertices are nonadjacent and a strictly concave quadratic when they are adjacent. An endpoint of this transfer has no greater energy and fixes one more coordinate. Iteration preserves the box and total mass. Conversely, at a minimizer the set of strictly fractional coordinates must be independent, or the strict concavity would permit a decrease. On its smallest box-and-mass face, energy is then affine and constant, since the minimizer is in the relative interior. Every vertex of that face must be among the minimizing endpoints. The verifier examines all 15 nonempty subsets of the four minimizing endpoints for \(K=32\). Their smallest box-and-mass faces have independent free coordinates and exclusively minimizing vertices only for the four singletons, each with no free coordinate. This rules out all additional real minimizers.

The floor-half interpretation agrees directly when \(n\) is even and the minimizing class masses are integers. The densities stated in the first and third rows concern continuous halves at every scale. The middle row holds literally for vertex subsets at every admissible scale. Run `node verify-direction-equality.mjs` beside the accompanying files for the determinants, edges, class sizes, minimizing vectors and face-exclusion test.
