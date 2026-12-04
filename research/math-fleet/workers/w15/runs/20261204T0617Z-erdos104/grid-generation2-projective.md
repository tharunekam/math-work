# Exact local collinearity dependency for the tripartite grid

In the dual projective plane, write the grid supports as points \(V_i,H_j,D_k\). At the standard grid they are \((1,0,-i),(0,1,-j),(1,1,-k)\), respectively. Cell \((i,j)\) requires the three points \(V_i,H_j,D_{i+j}\) to be collinear. **In a neighborhood of the standard grid, the other eighteen stressed collinearities imply the stressed cell \((4,2)\).** This holds for arbitrary real perturbations of the dual input points and is invariant under projective changes of chart.

## Support and free parameters

The coefficients \([X^iY^j](X-1)^2(Y-1)^2(X-Y)^2\), in rows indexed by \(i=0,\ldots,4\) and columns by \(j=0,\ldots,4\), are

\[
\begin{pmatrix}
0&0&1&-2&1\\
0&-2&2&2&-2\\
1&2&-6&2&1\\
-2&2&2&-2&0\\
1&-2&1&0&0
\end{pmatrix}.
\]

The support comprises the nineteen cells \(2\le i+j\le6\), using fifteen dual labels, five each of \(V,H,D\). There are thirty local point coordinates. The eighteen retained determinants are independent at the grid. Their zero set has dimension twelve, represented by six freely chosen seed points. The corresponding moduli space has dimension four after projective normalization.

Take seeds \(V_0,V_1,H_0,H_1,V_2,V_3\). At the base the first four form a projective frame. Normalize them to \((1,0,0),(0,1,0),(0,0,1),(1,1,1)\) in the indicated order, and write \(V_2=(1,A,B)\) and \(V_3=(1,C,D)\). The grid value of \((A,B,C,D)\) is \((2,0,3/2,0)\). The coordinates of the full base grid in this frame are proportional to \((i-1,i,0),(j,j,1),(k-1,k,1)\) for the three respective families.

## Nine joins and meets

In each indicated cell, join the two already known dual points. Intersect the two resulting lines to construct the new label.

| New label | First cell | Second cell |
|---|---|---|
| \(D_2\) | (1,1) | (2,0) |
| \(D_3\) | (2,1) | (3,0) |
| \(H_2\) | (0,2) | (1,2) |
| \(D_4\) | (2,2) | (3,1) |
| \(H_3\) | (0,3) | (1,3) |
| \(D_5\) | (2,3) | (3,2) |
| \(V_4\) | (4,0) | (4,1) |
| \(H_4\) | (0,4) | (1,4) |
| \(D_6\) | (2,4) | (3,3) |

The table uses every stressed cell except (4,2) exactly once. All intersections are transverse at the base. The dual line for cell \((i,j)\) represents the primal grid point \((i,j)\), so the two distinct cells in each row yield distinct lines. All parents from different families are distinct. This remains true in a neighborhood of the base.

For a reproducible polynomial identity, implement each join and meet as the cross product of the input three-vectors, removing common polynomial factors after each cross product. The accompanying script performs these operations in \(\mathbb Q[A,B,C,D]\). For the last cell it computes the three summands of
\[
V_4\mathbin{\cdot}(H_2\mathbin{\times} D_6).
\]
They have 1346, 1238, and 1360 nonzero monomials, respectively. Their coefficientwise sum is exactly zero. The script checks all eighteen constructed cell determinants as polynomial identities too. It substitutes the displayed base values into every reduced coordinate triple and checks each triple is nonzero and proportional to the intended grid point. No limiting interpretation at a singular specialization is needed.

## Consequence for sequences of actual point configurations

Take affine coordinate charts around all fifteen dual points. The twelve real seed coordinates and the eighteen retained determinants constitute smooth local coordinates. Order the points as in the table. The Jacobian is block triangular, and its two-by-two block for each new point is invertible by the transversality of the two lines at their meeting point. On the zero set of the eighteen determinants the remaining determinant vanishes identically by the construction. This assertion holds at any projectively equivalent grid realization. Determinants in different smooth choices of homogeneous representative differ by nowhere zero smooth factors locally.

In these coordinates write the omitted determinant as \(g(y,r)\), with twelve seed coordinates \(y\) and eighteen retained residuals \(r\). Since \(g(y,0)=0\) for all nearby \(y\), the fundamental theorem of calculus gives

\[
g(y,r)=\sum_a r_a \int_0^1 \partial_{r_a} g(y,sr)\,ds.
\]

For any sequence tending to the base with all nineteen residuals bounded by \(O(\rho)\), every limit of the residual vector divided by \(\rho\) lies in the image of the full determinant Jacobian at the base. Indeed, the coefficient functions in the integral converge, and the limiting omitted coordinate is precisely their base linear combination of the eighteen limiting retained coordinates. This remains true when the seed displacement divided by \(\rho\) is unbounded. It supplies the local integrability premise identified in `tripartite-grid-next.md`. When applying the existing stress, the determinants and stress coefficients must be expressed in the same local scaling.

The six unstressed cells use \(D_0,D_1,D_7,D_8\). The core conclusion already applies to every nearby realization of the other 24 cells. If the full realization manifold is desired, \(D_1,D_7\) each meet two existing lines, and \(D_0,D_8\) each move freely on one existing line. These extensions add two parameters to the core and yield fourteen local parameters for nineteen dual points. This result establishes a dependency for a particular finite projective configuration. A global reduction from arbitrary dense unit-circle incidences would require additional arguments.

## Reproduction

Run `python3 grid-generation2-projective.py` with SymPy installed. The exact output, including the integral coefficient matrix, all construction steps, per-point polynomial degrees and base specialization, is saved in `grid-generation2-projective.json`.
