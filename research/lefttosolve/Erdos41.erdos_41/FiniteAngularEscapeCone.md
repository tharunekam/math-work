# Positive angular measures for every finite-dimensional sixth defect

Fix m orthonormal bounded rank tests in a cubically bounded B₃ array. Write Z_n∈C^m for their normalized Fourier integrals at one uniform angle and pass to a joint field limit Z along the same subsequence as the physical quantile Q. Let G be a vector of independent standard proper complex Gaussians. Exact B₃ triple uniqueness gives convergence of all (3,3) moments of Z_n to those of G before truncation. All moments of total order below six converge to those of Z by uniform integrability whenever the corresponding lower moment is specified; in particular the proper second and fourth moments are Gaussian. Write A(ξ) for the vector of physical Fourier integrals of the tests at frequency ξ, as in [PhysicalSixthDefectOperator.md](PhysicalSixthDefectOperator.md).

For every nonnegative real-valued polynomial p on C^m homogeneous of bidegree (3,3),

    E p(G) − E p(Z) − ∫ p(A(ξ)) dξ ≥ 0.

The same single positive angular measure on the complex unit sphere represents the residual functional for *all* such polynomials. To see the inequality, restrict θ to |θ|≤B/n³ and integrate p(Z_n) there. At θ=ξ/n³ the coordinates divided by √n converge to A(ξ), uniformly on compact ξ ranges by dominated convergence and bounded physical locations. Homogeneity and the Jacobian cancel, yielding ∫_(−B)^B p(A). A bounded continuous cutoff equal to one on a ball and zero outside a larger ball, multiplying p(Z_n), loses o(1) on this same arc. On its complement the discarded polynomial is nonnegative. Send the ball radius and B to infinity. For a finite-dimensional matrix formulation, use the cone spanned by z^⊗3(z^⊗3)* for unit z; its positive normalized section is compact since the trace is fixed. The dual cone is exactly the Hermitian forms whose polynomials are nonnegative on all z. Finite-dimensional separation applied to the displayed inequalities therefore represents the entire residual tensor as an integral of these rank-one powers against a finite nonnegative measure. Removing the principal subtraction gives the same statement for the full sixth defect, since the principal tensor is itself an integral of rank-one powers. A scalar global circularization preserves the conclusions. Bounded tests suffice by approximation for any finite collection in L², using the bounded cubic maps and principal restriction inequality.

## Complete positivity in every marked coordinate system

For unit coordinate indices write c_ijk=E[|G_iG_jG_k|²]−E[|Z_iZ_jZ_k|²]. Fix k. The angular representation gives c_ijk=∫ |z_k|²|z_i|²|z_j|² dτ. Consequently the matrix in i,j is completely positive, meaning a sum or integral of positive rank-one matrices with nonnegative generating vectors. In particular

    c_ijk² ≤ c_iik c_jjk.

This conclusion is stronger than entrywise nonnegativity. It still holds after subtracting all principal contributions from these entries. The same representation implies positivity under any tensor partial transpose, since transposing a selected role conjugates that role in each generating tensor; use the full unsymmetrized tensor representation extended by the symmetric projection.

There is a small exact separation from the binary construction in [the coordinate link example](https://github.com/tharunekam/math-work/commit/046c178147c2b3b4774dc29d1c0b9f1a90cd2c3d). On the indices u,v,w=u+v, the three intensities under that example are (0,0,0),(2,0,2),(0,2,2),(2,2,0), each with probability 1/4. Thus c_uuw=c_vvw=0 but c_uvw=1. A single nonnegative polynomial detecting the failure is |z_w|²(|z_u|²−|z_v|²)². Its Gaussian expectation is 2. Its binary expectation is 4. The stress test concerns that law's compatibility with tangible escaped sixth moments, independently of any physical modulation or singular support.

## The mixed signed quadratic test

Let f be orthogonal to a finite orthonormal family spanning V. For any complex operator K on V put Q_K(Z)=Z_V* K Z_V−tr K, with the coordinate vector ordered in the same basis. The above positivity applied to |Z(f)|² |Z_V* K Z_V|², together with the exact lower moments for the terms involving tr K, gives

    E[|Z(f)|² |Q_K(Z)|²] + ∫ |A_f(ξ)|² |A_V(ξ)*K A_V(ξ)|² dξ
       ≤ ||f||² ||K||_HS².

The right hand side uses proper complex Gaussian independence between G(f) and G_V, and E|G_V* K G_V−tr K|²=tr(K*K). This holds for non-selfadjoint K and signed linear combinations on the diagonal. The principal term contains no trace subtraction: the bounded constant vanishes at the homogeneity of the escaping arc. Approximation extends the centered quadratic map and the displayed inequality to Hilbert–Schmidt K on f^⊥. This yields the full signed test in addition to inequalities derived from nonnegative coordinate link coefficients.

These are necessary representation constraints, not a realization theorem for a complete nonlinear limiting field.

