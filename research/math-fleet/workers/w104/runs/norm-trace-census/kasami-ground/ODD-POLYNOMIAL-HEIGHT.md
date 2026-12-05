# An effective odd-degree bound from the square-root Frobenius correspondence

Let m=2p+1 and let q=2^m. For odd D,u≤2^s, 1≤a<m, and

    m ≥ 144s + 540,

a four-uniform ambient permutation with CRT residues d≡2^aD modulo q−1 and d≡u modulo q+1 can occur only when D is a Gold or Kasami core with index coprime to m. For u=1 the same holds at a=0. In particular the two cores can vary polynomially with the half-field size; the bound is simultaneous over the full middle range of rotations. Together with POLYNOMIAL-HEIGHT.md this provides one explicit necessary condition in both half-degree parities. The following effective fixed-point argument replaces the qualitative large-iterate use of Hrushovski–Lang–Weil.

## Counting twisted fixed points

Let X be a geometrically integral affine binary surface with a binary endomorphism θ satisfying θ²=Fr₂. Here Fr₂ denotes the coordinate (relative) binary Frobenius on the finite-field model after scalar extension. Suppose X has a projective compactification Y on which θ extends and both X and its complement are invariant under the extension and inverse image. For p≥1 put γ=θ Fr₂^p=θ^(2p+1). Its square is Fr₂^(2p+1), so it has finitely many fixed geometric points. The tangent map of γ vanishes at every one because γ contains a positive Frobenius factor. Equivalently its pullback on the local maximal ideal maps into its square. Thus the induced normal-cone map has no nonzero fixed point, even when the compactification or its boundary is singular.

Apply the proper Lefschetz–Verdier trace formula on Y to the extension by zero j_! of the constant ℓ-adic sheaf on X, for any odd ℓ. The isomorphism γ^*j_!Q_ℓ≅j_!Q_ℓ follows from inverse-image stability. By Y. Varshavsky, “Local terms for transversal intersections,” Corollary 4.11, https://www.cambridge.org/core/journals/compositio-mathematica/article/local-terms-for-transversal-intersections/AD273B3043D9AADF4A522F51F1178575, the actual local terms equal the naive stalk terms here. A fixed point inside X contributes one and every boundary point contributes zero. Therefore

    |Fix_X(θ^m)| = Σ_i (−1)^i Tr((θ^*)^m | H_c^i(X,Q_ℓ)).

The finite dominant map θ has degree two, since its square is degree four on a surface. On H_c^4 of the geometrically integral surface the pullback acts by degree, giving the leading term 2^m. By Deligne's weight bounds each eigenvalue of Fr₂ on H_c^i has every complex absolute value at most 2^(i/2), hence each θ^* eigenvalue has absolute value ≤2^(i/4). There is no cohomology above degree four. If B_X is the total compact ℓ-adic Betti number, then

    |Fix_X(θ^m)| ≥ 2^m − B_X 2^(3m/4).

These uses of proper trace, compactly supported weights, and top cohomology apply to varieties of finite type and do not require smoothness of X.

## Surface, compactification and complexity

For a nonexceptional D use the binary plane ground component C given by the Hernando–McGuire theorem as in the preceding notes. For the physical odd-half-degree slice use the two four-coordinate labels (x_i,x′_i,t_i,w_i), i=1,2, where w_i²+w_i=t_i+1, t₁^A=y₁R_u(t₂)^B, t₂^A=y₂R_u(t₁)^(2B). The map θ swaps these two labels and squares the former first. For u=1 use the monomial version; the same simultaneous AS rank-two argument applies. Work on the open where y_i,t_i,P_u(t_i) and both diagonal differences are nonzero. Encode that restriction by one inverse-product variable v exactly as in POLYNOMIAL-HEIGHT.md.

The entire restricted scheme has a unique geometric irreducible component and is reduced. One way to see this without an effective decomposition is to start with the two affine ground curves before the diagonal deletions, keeping the selected integral plane factors. Their finite coordinate algebras over their own y-line are torsion-free, hence flat. The product base changes flatly to the t-plane where the rational functions are defined. Its generic algebra is a field by the independent-branch proof (or monomial-isogeny proof for u=1). Adjoining the two AS roots is finite flat with generic algebra a field by the rank-two argument. Localizing by the physical guard gives the claimed integral affine scheme. Thus one may apply a Betti bound directly to the displayed equations. Forgetting v identifies X with a locally closed subset of the product of its two affine label spaces. Embed each in its own projective four-space and take the closure Y of X in their product. Swapping the slots and squaring every homogeneous coordinate of the former first defines a morphism of this product with square Fr₂. It restricts to Y and X. If θ(z)∈X then Fr₂(z)=θ²(z)∈X, which implies z∈X since X is binary-defined. This verifies all compactification conditions in the fixed-point formula.

The two ground curve equations, two cleared crossed equations, two AS equations and one guard give seven equations in nine affine variables (there is one equation for each ground factor and each crossed relation). Put S=2^s. Outside the central strip |a−p|<3s+7 the tail estimates of POLYNOMIAL-HEIGHT.md apply: in the upper tail m−a=p+1−(a−p), adding at most a factor two to the degree estimate, still absorbed by 2^7>96. Inside it, A≤64S⁴ and B≤64S³, so every equation has total degree d₀≤1024S⁴, including the doubled exponent in the second crossed equation. D. Wan and D. Zhang, “Betti number bounds for varieties and exponential sums,” Theorem 1.1.2, https://arxiv.org/abs/2501.12623, give

    B_X ≤ 3^7 binom(15,6) (2d₀+1)^9 < 2^(133+36s).

It follows that the displayed m bound gives 2^(m/4)>B_X, hence an actual fixed point. The fixed equations force both labels into GF(2^m), the second equal to the 2^(p+1)-st power of the first. Since m is odd, w₁²+w₁=t₁+1 gives absolute trace one. This is the exact physical specialization, producing four distinct ground and two distinct nonground inputs at one common output.

Finally D=1 has constant ground derivative. For an exceptional core with g=gcd(j,m)>1, odd m makes g≥3; the derivative is already one on its 2^g-element subfield after any rotation. Thus only the coprime-index Gold/Kasami cases can remain. When u=1 and a=0, the one-variable small-Kummer argument treats a nonexceptional D with its odd t≤S, as on the even side. Neither this bound nor its even analogue resolves the aligned a=0 case for arbitrary torus u>1.
