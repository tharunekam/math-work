# Every rotation of a fixed Kasami restriction, via a quadratic descent

Let K=GF(2^m), H=GF(2^p) with m=2p and p odd, L=GF(2^(2m)). Suppose gcd(j,m)=2, ρ=2^j, D=ρ²−ρ+1, and b=2^aD modulo 2^m−1. The ambient exponent is b on K and one modulo 2^m+1. If

    m ≥ 80 min(j,m−j) + 120,     1 ≤ j < m,

then this ambient power has differential uniformity at least six for every rotation a. Thus for every fixed nonzero orientation j, all rotations simultaneously cease to qualify, including rotations that change with m. The proof covers the midpoint rotations left by KASAMI-GROUND.md and combines with its curve bounds outside that range. No asymptotic claim for arbitrary orientations near m/2 follows solely from this bound.

## A trace-overlap surface for an arbitrary odd D

Take any fixed odd D≥3 and put F(X)=X^D+(X+1)^D, a polynomial of degree P=D−1 with P distinct simple roots over the algebraic closure. For a=p+c choose

    A=D·2^max(c,0),      B=2^max(−c,0),      Δ=A²−B².

The two integers A,B are coprime, Δ≠0, and A/B differs from every integral or fractional power of two. Suppose b−1 is a unit modulo |K|−1. We seek a nonzero x-derivative F(x) and a nonzero s∈K with s^(b−1)=F(x)^(2^a) and absolute trace one. Writing s=t^(2^max(c,0)), the multiplicative equation is exactly

    t^A = F(x) (t^Q)^B,        Q=|H|.

Indeed if c≥0 take an inverse c-fold binary Frobenius on the original equation then conjugate by Q; if c<0 take (−c) binary squares then conjugate. The traces of s and t agree. Thus, writing K as a quadratic H-algebra, impose this equation together with norm(t) nonzero and

    w²+w=Tr_(K/H)(t)+η,       w∈H,    Tr_(H/F₂)(η)=1.

These H-equations allow coefficients depending on the chosen field model and twist. In particular their rational solutions impose exactly the desired trace-one condition on t.

Over algebraically closed constants the conjugate coordinates x₁,x₂ and t₁,t₂ split apart, and the open torus equations become

    F₁=t₁^A/t₂^B,     F₂=t₂^A/t₁^B,      Fᵢ=F(xᵢ).

The monomial map is a torus isogeny of total degree |Δ| (its exponent matrix has determinant Δ). In its pullback to the independent x₁,x₂, the element t₁ satisfies t₁^Δ=F₁^A F₂^B. At a simple zero of F₂ the right-hand valuation is B, coprime to |Δ|. Therefore adjoining t₁ has degree at least |Δ| by its ramification denominator, including any inseparable degree. This equals the full possible degree. The generic algebra is a field, and the complete open pullback is integral because the torus isogeny is finite flat. All of this holds after base change to algebraically closed constants.

## Independence of the trace character

It suffices to show that t₁+t₂ is still nontrivial modulo Artin–Schreier after treating x₂ as a transcendental constant and algebraically closing that enlarged constant field. Set e=F(x₂), transcendental over the algebraic closure k₀ of F₂. Choose compatible roots of this nonzero element. For the curve in x₁ over the enlarged algebraically closed constants use U^Δ=F(x₁) and write

    t₁=e^(B/Δ) U^A,        t₂=e^(A/Δ) U^B.

These satisfy the two equations and generate the corresponding field, since gcd(A,B)=1. The U-curve already has a model over k₀. It is integral by the simple finite zeros of F(x₁), including even |Δ|. At a pole of U take a local uniformizer of its normalization over k₀; the Laurent coefficients of U, U^A and U^B thus belong to k₀. To reduce an AS principal part to odd pole orders, a contribution with pole order n2^i, n odd, yields its coefficient to the 2^(−i)-th power at pole n. Every nonzero polar coefficient coming from U^A consequently carries the scalar e^(B/(Δ2^i)); that from U^B carries e^(A/(Δ2^i)). The scalars indexed by different i in one family are distinct. Across the two families they are distinct because A/B is not a binary power. For a fixed odd pole n and a specified i there was just one Laurent coefficient in each family. Distinct rational monomials in the transcendental e are linearly independent over k₀ (raise to a common denominator in the exponent). Choose any nonzero polar term of U^A. Its coefficient survives the reduction at its odd pole. Therefore t₁+t₂+η is not AS-trivial. The AS double cover is geometrically integral. This proof includes Δ<0 and inseparable torus isogenies.

## Explicit point and orientation bounds

Adjoin an affine variable v with v t₁t₂=1, equivalently v N(t)=1 before splitting. Then no boundary points need be removed. In six affine variables the four defining degrees are ≤M₀,M₀,3,2, where M₀=max(A,P+B). The geometrically integral affine surface has degree δ≤6M₀² by Bézout. By Cafure and Matera, “Improved explicit estimates on the number of solutions of equations over a finite field,” Finite Fields Appl. 12 (2006), Theorem 7.1, https://arxiv.org/abs/math/0405302, for Q>6δ² its rational point count differs from Q² by at most (δ−1)(δ−2)Q^(3/2)+5δ^(13/3)Q. In particular Q≥16δ^5 suffices for a rational point. It gives an actual t∈K, x∈K, Tr_K(t)=1, and F(x)≠0. This trace-overlap theorem itself is independent of any four-input assertion for F.

Return to Kasami D with gcd(j,m)=2. Its ground derivative yields four inputs at every F(x), as proved in KASAMI-GROUND.md. For the overlap above, two nonground inputs at the same rotated output follow from ξ²+ξ=s². If gcd(b−1,|K|−1)>1, the radial bound already yields at least ten inputs, which also disposes of all even a. For the remaining odd a use the one-variable curve of the preceding note when c≤−4j−3, taking t_curve=2^a D−1, or when c≥2j+3, taking t_curve=D−2^(m−a). Since P,D<2^(2j), both meet 4P|t_curve|+4≤2^p under m≥80j+120. Any positive t_curve in the second case is >ρ, since m−a is odd and 2j is even. In the midpoint band −4j−3<c<2j+3 we have A<2^(4j+3), P+B<2^(4j+4), so δ<2^(8j+11) and 2^p≥16δ^5 by the same displayed threshold. Finally D_j≡2^(2j)D_(m−j) modulo 2^m−1, so one may take the smaller orientation and adjust the rotation. The inverse of any such ambient permutation has the same differential uniformity.
