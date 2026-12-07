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

## A sharp spherical example with genuine abstract escaped moments

For each d≥2, let U be uniform on the complex unit sphere in C^d, and let X be an independent nonnegative variable equal to 0 with probability 1/(d+1) and to d+1 otherwise. For Z=√X U, the first two moments of X are d and d(d+1), exactly the first two moments of the squared norm of a standard complex Gaussian vector G. Its third moment is d(d+1)², compared with d(d+1)(d+2) for G. The radius-direction independence of G therefore gives the exact Gaussian second and fourth moments for Z and the positive cubic defect operator 6I/(d+2) on the symmetric cubic tensor. The residual defect has the actual nonnegative spherical angular representation.

The spherical example attains the largest possible total trace defect. Every law with these first two radial moments obeys E[X³]≥(E[X²])²/E[X]=d(d+1)² by Cauchy–Schwarz. Equality requires X to be constant on its positive support, hence fixes precisely the two-point radial distribution above. Take f=e_d and the standard basis of f^⊥. The link matrix (c_ijd) on the other indices is (J+I)/(d+2), since a distinct pair has Gaussian mixed moment one and a repeated pair has moment two. Its largest eigenvalue d/(d+2) tends to one. Thus the normalized link bound of one remains sharp over abstract fields obeying the full finite-dimensional escaped-moment constraint. No integer B₃ realization is claimed.

In fact these distributions are genuine weak limits of laws with *exact* Gaussian balanced moments through total degree six. Set m₁=d, m₂=d(d+1), m₃=d(d+1)(d+2). For M tending to infinity put

    b=(M m₂−m₃)/(M m₁−m₂),
    p_M=(m₂−b m₁)/(M(M−b)),     p_b=(M m₁−m₂)/(b(M−b)),
    p_0=1−p_M−p_b.

For all sufficiently large M these are nonnegative probabilities on {0,b,M}. Indeed 0<b<d+1<M, p_M>0, and p_0→1/(d+1). The first and second moments are m₁,m₂ by substitution; the third is (M+b)m₂−M b m₁=m₃ because x³=(M+b)x²−M b x on this three-point support. As M→∞, b→d+1 and p_b→d/(d+1). Taking the same independent spherical direction U proves the assertion. Rare large radii carry precisely the escaped mass, uniformly in direction.

The link constant also survives a no-zero-atom scalar requirement. Take a small x₀>0 and put the radius-squared variable on {x₀,x₁}, with x₁=(m₂−m₁x₀)/(m₁−x₀) and upper probability (m₁−x₀)/(x₁−x₀). Its first two moments remain exact and its third tends to the preceding minimum as x₀↓0. For d≥2 the squared modulus of every nonzero scalar projection has an absolutely continuous distribution, since a fixed projection of U has squared modulus distributed as a scaled Beta(1,d−1). This gives the same limiting sharp constant within the positive-angular-cone class with continuous scalar intensities.

These are necessary representation constraints, not a realization theorem for a complete nonlinear limiting field.

