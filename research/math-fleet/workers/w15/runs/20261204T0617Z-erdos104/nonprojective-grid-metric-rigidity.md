# Metric rigidity for arbitrary nondegenerate realizations of the nineteen-cell core

**Ordinary mathematical theorem.** The generic metric rigidity result does not require a projective image of equally spaced lines. Consider any real planar arrangement of fifteen oriented support lines A0,...,A4,B0,...,B4,E2,...,E6 with nonzero pairwise nonparallel normals, and nineteen pairwise distinct points c_ij at which A_i,B_j,E_(i+j) concur for 0<=i,j<=4, 2<=i+j<=6. Choose arbitrary signs for the unit normals as the primal base points on the unit circle. For every such fixed arrangement, a generic affine metric deformation of its center arrangement has actual local unit-circle coincidence, simultaneously for all orientation assignments. More precisely, there is a rank-one positive-definite metric perturbation from any given metric along which, for all sufficiently small positive parameters, the local coincidence theorem holds; the order of vanishing of each scalar stress at parameter zero is at most fourteen.

This applies to nonprojective realizations, including nondegenerate configurations dual to smooth cubic group-law grids. It does not assert rigidity in every *fixed* metric, and does not force the arrangement out of arbitrary dense unit-circle systems. The exact exceptional splitting from grid-metric-exceptional-splitting.md shows why a universal fixed-metric assertion for the small stencil is false.

## 1. Parallel redrawings are always homothetic

Write the raw line equations N_l dot x=h_l^0. Suppose arbitrary alternative heights H_l and cell positions W_e satisfy the same concurrence relations with the same raw normals N_l. We show W_e=U+sigma c_e for all nineteen cells, for some translation U and real scale sigma (including zero). This uses no equal-spacing or projectivity hypothesis.

Start with the two anchor cells (0,2),(0,3) on A0. Both W anchors lie on a line with normal N_A0; their difference is a scalar multiple of the nonzero original anchor difference, since the latter is also parallel to that line. Choose sigma to be that scalar and U to match the first anchor. This matches both W anchors. Each support containing a matched cell has its alternative height fixed to N_l dot U+sigma h_l^0. A new cell with two already fixed supports must match U+sigma c_e, because their two normals are independent and determine their intersection uniquely. Its third support then also has its height fixed.

The following explicit bootstrap order reaches every cell. Initially fixed supports are A0,B2,B3,E2,E3. The table lists a next cell and the newly fixed support, if any. Each cell has at least two previously fixed supports.

| Cell | New support |
|---|---|
| (1,2) | A1 |
| (1,1) | B1 |
| (1,3) | E4 |
| (0,4) | B4 |
| (1,4) | E5 |
| (2,1) | A2 |
| (2,0) | B0 |
| (2,2) | none |
| (2,3) | none |
| (2,4) | E6 |
| (3,0) | A3 |
| (3,1) | none |
| (3,2) | none |
| (3,3) | none |
| (4,0) | A4 |
| (4,1) | none |
| (4,2) | none |

Together with the two anchors these are exactly the nineteen core cells. Hence every parallel redrawing, including a collapsed one, is a translation and uniform scaling of the original arrangement. In particular the alternative-height solution space has dimension three. This improves the previous argument based on affine consecutive differences, which applied only to projective grid charts.

## 2. A nonzero metric coefficient is forced for every realization

The eighteen construction rows and omitted row e*=(4,2) from grid-generation2-local-rigidity.md retain their exact local closure at this arrangement. The raw polynomial cross-product identity holds for arbitrary seeds, because it was proved on the generic projective-frame chart and the raw expression is polynomial. Each of the nine join/meet steps is nondegenerate: the two cells are distinct and the supports at every cell are independent. Thus near the given arrangement the eighteen equations locally imply the omitted one. The eighteen retained determinant rows have independent differentials by the triangular construction Jacobian (two independent equations for each new line). The full concurrency Jacobian has rank exactly eighteen.

For each cell choose any nonzero triple alpha_(e,l) with

    sum_(l in e) alpha_(e,l) N_l=0.

Every alpha is nonzero because the three pairs of normals are independent. Let T_l=JN_l, choose a reference point c_l on support l, and write c_e=c_l+t_(e,l) T_l when l is incident with e. In local angle and height coordinates, differentiating the concurrency determinant at its zero gives a nonzero row multiple of

    sum_(l in e) alpha_(e,l) (delta h_l-delta N_l dot c_e)=0.

For example subtract the first two determinant columns times the coordinates of c_e from the offset column. At the base the latter column becomes zero, so the determinant derivative is the cofactor row applied to the residual derivative. The cofactor coefficients are proportional to alpha. Each delta N_l can be taken tangent to its raw normal, so the reduced linearization is equivalent, by invertible changes of the two line variables, to rows

    sum_(l in e) alpha_(e,l) (B_l+K_l t_(e,l))=0.

This 19-by-30 matrix has rank eighteen. Let lambda_e be a nonzero vector in its one-dimensional left kernel. Its omitted-cell coordinate lambda_e* is nonzero, since the eighteen other rows are independent. Define the per-line weights

    omega_(e,l)=lambda_e alpha_(e,l).

They have zero sum and zero first t moment on every line. On the three-cell line A4, the weight at e* is nonzero. Its three t values are distinct because its three cells are distinct. If the second moment also vanished, the 3-by-3 Vandermonde matrix on those values would force all three weights zero. Therefore

    kappa_l = sum_(e incident to l) omega_(e,l) t_(e,l)^2

satisfies kappa_A4!=0. This is the required nonzero metric coefficient without any special formulas for the projective chart or its stress array.

## 3. Generic metric stress and actual nonlinear local rigidity

Apply an invertible linear map L to the center arrangement and M_l=L^{-T}N_l to the raw normals. The same alpha coefficients still eliminate the center coordinates, since sum alpha M=0. The transformed tangent L T_l is parallel to JM_l and has nonzero norm. Thus the same t values and the two moment conditions hold after L, and the reduced matrix has the same rank and left kernel.

For oriented primal base points v_l=s_l M_l/|M_l|, the necessary second-order equations after eliminating the translation and nonzero scale of a normalized split are

    v_l dot d_e = B_l + K_l (Jv_l dot Lc_e) + |Lc_e|^2/2.

Multiply by s_l|M_l|, then take the alpha linear combination at each cell and sum against lambda. The center velocities, constants and tangential terms cancel. The remaining forcing, apart from the positive factor 1/(2|det L|), is

    H_s(G) = sum_l s_l kappa_l (T_l^T G T_l)^(3/2),     G=L^T L.

The calculation uses |M_l|=|LT_l|/|det L| and sum omega |Lc_e|^2=kappa_l |LT_l|^2. By rank eighteen the zero of this scalar is precisely the consistency condition for the prescribed second-order system; the two independent normal equations recover each cell's second-order vector. Nonzero H rules out that system.

Here is why this gives actual local rigidity rather than merely a jet obstruction. Suppose distinct-center realizations approach the oriented base. Translate one center to zero, divide all centers by the maximum split rho, and take limits. The exact normalized incidence equations imply these limiting centers are a parallel redrawing of the given arrangement. Section 1 forces the form U+sigma Lc_e, and sigma!=0 because the normalized limits include zero and a vector of norm one. This limiting auxiliary arrangement has the same nondegenerate construction. Reconstruct the nine auxiliary lines exactly from the six seeds as in the previously proved projective closure argument: each new line is determined by its two transverse dual joins, so residuals O(rho) give O(rho) correction to the arrangement and its intersections. Unit normal signs may be chosen continuously. The eighteenth-to-nineteenth identity forces the last row too. Subtract the exact reconstructed incidences from the actual normalized contact equations and divide by rho. This yields the same necessary second-order equations above, after absorbing U and sigma into the free constants/tangential coefficients. This argument allows arbitrary angular drift of the actual primal points; only the errors relative to the reconstructed arrangement are O(rho). Hence H_s(G)!=0 implies actual local coincidence of all nineteen named circles.

For any fixed starting positive-definite metric, use its square root as the starting L and work in those coordinates. Since the fifteen directions T_l are pairwise nonparallel, there exists a unit u with pairwise distinct ratios r_l=(u dot T_l)^2/|T_l|^2. Along the perturbation G(t)=I+t uu^T, H_s is a linear combination of (1+t r_l)^(3/2), with coefficients C_l=s_l kappa_l |T_l|^3 and C_A4!=0. The derivatives of orders 0 through 14 cannot all vanish at t=0: the falling-factorial coefficients are nonzero and the resulting moment equations are a nonsingular Vandermonde system. Therefore H_s has a nonzero Taylor term of order at most fourteen. There are finitely many orientation choices, so one sufficiently small positive t interval avoids their stress zeros simultaneously. The exceptional metric set has empty interior and is contained in the zero set of a nonzero polynomial obtained by the radical sign product as before.

## 4. Research consequences

The only geometric assumptions needed for the generic metric statement are the exact abstract nineteen-cell concurrency, distinct cell points and pairwise nonparallel normals. It therefore extends the local method beyond projectively transformed integer grids. The uniform large-projective-grid theorem is still separate: its degree argument uses explicit rational dependence on translated a,b, and it has not been transferred to nonprojective cubic realizations.

A concrete next route is to take a smooth cubic dual grid A_i=A+iR,B_j=B+jR,E_k=-A-B-kR and study the stress for translated windows as an algebraic function of the two group parameters A,B. If suitable radical square-class independence can be established, a degree/intersection argument on the cubic product may force a nonzero window uniformly. Special points at infinity, isotropic tangencies, torsion step sizes and degenerating arrangements require care. No such global cubic argument is claimed here, and no unrestricted positive-density extraction is established.

This theorem is ordinary mathematics and has not been formalized end-to-end. The unrestricted Erdős 104 statement remains open; the metric results do not weaken or replace it.
