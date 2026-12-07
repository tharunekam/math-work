# The real exponent for four-rich lines near a fixed-degree curve

Let S be n real planar points with at most four on a line. Suppose all but m lie on a curve of degree at most d. The complex incidence theorem used in `FIXED-CURVE.md` and a real incidence theorem of Solymosi and Zahl give

    t₄(S) ≤ C_d n^(12/7) + m(n−1)/3.

Here d is fixed. The following argument explains the passage from planar points on curves to the one-dimensional real Cartesian factors required by the latter theorem. This is a deduction from published incidence results, with no proof of unrestricted H2.

## Transfer to real coordinates

Fix three irreducible complex plane curves Γ₁, Γ₂, Γ₃ of degrees at most d, allowing repeated labels, such that their union has degree at least four. Use these curves only for the component triples selected in `FIXED-CURVE.md`. The complex collinear-triple theorem of Raz, Sharir and de Zeeuw gives O_d(N^(11/6)) ordered collinear triples of distinct points from three sets of at most N points on these curves. If disjoint sets are used in the formulation, independently color all points by three equiprobable colors and retain color i in the ith set. Each ordered triple of distinct points survives with probability 1/27, so that formulation implies the same bound.

Choose a real direction for projecting the plane to the affine line such that its point at infinity lies on none of the projective closures of the three curves. A common real direction exists since only finitely many directions are excluded. Call the projection π. On Γᵢ it is a finite algebraic map, with at most d preimages for each coordinate. Indeed, after a real linear change of variables the defining polynomial is monic in the second coordinate up to nonzero constant. The product map Π = π × π × π on Γ₁ × Γ₂ × Γ₃ is therefore finite, closed, and has fibers of size at most d³.

Let V be the closed zero locus of the collinearity determinant in that product. The determinant is not identically zero because our curves are nonlinear and one can choose three noncollinear points. Thus its irreducible components have dimension at most two. Omit any component contained in the union of the three pairwise point-diagonals. The remaining components cover every ordered collinear triple of distinct points. Degrees and numbers of components are bounded in terms of d by Bézout.

For each remaining two-dimensional irreducible component W, its image Z = Π(W) is a closed irreducible surface in complex three-space. Write Z = Z(f) for an irreducible polynomial of degree bounded in terms of d. Let D denote the union of point-diagonals. The image E = Π(W ∩ D) has dimension at most one, since W is irreducible and W is not contained in D. Its degree is bounded in terms of d by intersection and linear projection. A bounded-degree curve in three-space contributes O_d(N) points to any product of three sets of cardinality at most N. To see this, on each irreducible curve component take one nonconstant coordinate. Each coordinate fiber meets that component in at most its degree, by Bézout.

For arbitrary complex coordinate sets A₁, A₂, A₃ of size ≤ N, lift each to its full preimage on Γᵢ, of size ≤ dN. Every point in Z outside E lifts to at least one triple in W with distinct points. Distinct projected triples have disjoint fibers. Counting the lifts by the complex collinear-triples theorem and adding the exceptional curve E gives

    |Z ∩ (A₁ × A₂ × A₃)| = O_d(N^(11/6)).

This power saving for all complex Cartesian products excludes both exceptional cases of the Elekes–Szabó trichotomy: a coordinate-independent polynomial and an additive-group surface admit complex Cartesian examples with order N² zeros. See Solymosi–Zahl, Theorem 1.3 and the paragraph immediately after it. Their Theorem 1.4 now applies to the same f on real Cartesian products and gives O_d(N^(12/7)). For unequal sizes one can enlarge all three coordinate sets to N. The degree dependence stays uniform throughout.

Project each of the original three finite sets of real planar points by π. The coordinates are real because the map was chosen real. Each projected triple has at most d³ lifts. The lower-dimensional components of V contribute O_d(N) projected triples as before. Summing over the boundedly many components proves O_d(N^(12/7)) distinct real collinear triples for the selected curve labels. The choice of component triples, the deletion of O_d(1) exceptional points and the bound m(n−1)/3 for lines through outliers are as in `FIXED-CURVE.md`. The four-point line bound follows.

## The two translated real parabolas

For the real configuration on y=x² and y=x²+1, the surface in the preceding argument is especially simple. Every four-point line meets each parabola twice. Write u,v for the two abscissae on the upper parabola and x for either abscissa on the lower. Viète's formulas give (x−u)(x−v)=1. Conversely, for each such triple with u≠v the upper pair determines its line. Each four-point line contributes four ordered triples (x,u,v).

The polynomial (x−u)(x−v)−1 is irreducible over the complex numbers: as a degree-one polynomial in v, its two coefficients in C[x,u] are coprime. It depends on all variables. Locally its solution is v = h(x,u) = x−1/(x−u). An additive representation φ(v) = ψ(x)+θ(u) would make h_x/h_u = ψ'(x)/θ'(u). But h_x/h_u = −((x−u)²+1), and the mixed derivative of log |h_x/h_u| on the real regular locus is

    2((x−u)²−1) / ((x−u)²+1)².

This rational identity also holds locally over C with any analytic logarithm. Its numerator is not identically zero, ruling out the generic local additive representation. Theorem 1.4 gives O(n^(12/7)) real solutions. The two-curve example over odd prime fields in the worker's field notes instead has t₄/n² tending to 1/16.

## Sources

- Orit E. Raz, Micha Sharir and Frank de Zeeuw, *Polynomials vanishing on Cartesian products: The Elekes–Szabó theorem revisited*, Duke Mathematical Journal 165 (2016), 3517–3566, Theorem 6.1. https://doi.org/10.1215/00127094-3674103
- József Solymosi and Joshua Zahl, *Improved Elekes-Szabó type estimates using proximity*, Journal of Combinatorial Theory, Series A 201 (2024), 105813, Theorems 1.3 and 1.4. https://doi.org/10.1016/j.jcta.2023.105813
- György Elekes and Endre Szabó, *On Triple Lines and Cubic Curves: The Orchard Problem Revisited*, Theorem 4.3 for the fixed-degree four-in-a-line problem. https://doi.org/10.1007/s00454-023-00556-3

## Growing covers

For k curves of degree at most d covering all but m points, use the blocks in CURVE-COVERS.md. There are at most (d+1)k blocks of size s=⌈n/k⌉ when k≤n. Each admissible ordered triple of blocks contributes O_d(s^(12/7)) proper collinear triples in the real plane. Therefore

    t₄(S) ≤ C_d(k^(9/7) n^(12/7) + kn) + m(n−1)/3.

For k>n the pair bound suffices. In particular k=o(n^(2/9)) and m=o(n) imply t₄(S)=o(n²). Conversely, positive density and m=o(n) force k=Ω_{d,ε}(n^(2/9)). CoverAggregation.lean verifies the power bookkeeping after assuming the incidence estimate.
