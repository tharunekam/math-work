# Quadratic weights, branch fields and an explicit rank-raising family

Let v=A/C be a rational map of degree two from the parameter line to the weight line, with A,C coprime binary quadratics, B=C−A, and D=v(1−v). Consider E'_D given by Y²=X³+16D² with pivot P=(−4D,4D(2v−1)). Put K=Q(ω), where ω is a primitive cube root of unity. Let j be the number of the three fibers A=0,B=0,C=0 that are double. Let h be the number of those fibers that are irreducible quadratics over K. The remaining fibers split over K.

**Branch-field bound.** The rational function field rank of E'_D over Q(s) is at most 4−j−h. In particular a quadratic weight with all three fibers nonsplit over K has rank one. The earlier rank-one-family obstruction rules out two distinct compatible columns in this case, for this weight without further base change. A rank-three quadratic weight must have at least two of the three fibers split into distinct K-rational points.

Let H be the smooth cyclic cover W³=ABC, which differs from W³=D by multiplying the cubic root by C. The 6−j branch points of H→P¹ have exponents eᵢ equal to 1 or 2. Their sum is 6. All branch points are totally ramified and H has genus g=4−j. Write Rᵢ for their points on H and ρ for deck rotation. The following isomorphism on geometric points is equivariant for Galois over K:
$$
 J(H)[1-\rho] =
 {(a_i)\in\mathbf F_3^{6-j}: \sum a_i=0}/\langle(e_i)\rangle.
$$
To verify the formula, send a weight-zero integer lift to the class of ∑aᵢRᵢ. Changing a lift by a multiple of 3 leaves this divisor class unchanged because 3(Rᵢ−Rⱼ) is a pullback from the line. If such a divisor is principal, its function is an eigenfunction for ρ, hence has the form W^e f(s); its valuations at the branch points are eeᵢ modulo 3. Conversely that vector gives a relation, by adjusting a fiber divisor in the divisor of W. The resulting group has order 3^g, equal to the norm of 1−ρ on the Jacobian, since ρ has no invariants and satisfies 1+ρ+ρ²=0. This proves the equality.

Rational sections induce rational maps H→E₀, with E₀ given by y²=x³+16. These induce homomorphisms J(H)→E₀. A map inducing zero is constant, and equivariance restricts the constants to the three flexes. Rationally independent sections give homomorphisms independent over Z[ω]: conjugation sends ω to ω² and fixes the homomorphisms, so a relation over Z[ω] gives two rational-integer relations. Thus if the rank is r, the combined homomorphism J(H)→E₀^r is surjective. Over K it commutes with the action of Z[ω].

Put π=1−ω and pass to the 3-adic Tate module over the ramified quadratic ring Z₃[ω]. The image lattice L of T₃(J(H)) in V₃(E₀)^r has full rank r over Z₃[ω]. Galois over K acts by one scalar character on all r copies. This scalar is congruent to 1 modulo π because E₀[π] consists of three rational flexes. Consequently the quotient L/πL of T₃(J(H))/π is trivial of dimension r, independently of any isogeny index. The latter module is the geometric J(H)[π] above. Its Galois action factors through an elementary 2-group permuting the individual pairs in the three branch fibers. In characteristic three this representation is semisimple. Its trivial multiplicity is the number of Galois orbits minus two, from first taking the augmentation kernel and then dividing by the invariant exponent relation. There are 6−j−h orbits. This proves the bound. For example, v=(s²+s+2)/(3s²+4s+5) has discriminants −7, −15 and −44, all nonsquares over K, and therefore has rank one.

A separate geometric bound is r≤3−j. The elliptic K3 surface has six simple type-IV fibers for j=0; each collision of two produces a type-IV-star fiber, increasing the root rank by two. The trivial lattice has rank 14+2j. The Néron–Severi rank is at most twenty, and r independent rational points produce 2r geometric independent points by complex multiplication. In particular any quadratic map branched at two of 0,1,infinity has rank one. Equivalently the same bound follows from the dimension 3−j of the ρ-holomorphic-differential eigenspace on W³=ABC (exponents j of order two and 6−2j of order one).

## A quadratic family of exact rank two

Take
$$
 v=\frac{1-s^2}{s^2+1/2},\qquad
 w=\frac{(s-1)(s-1/2)}{2s^2+1}.
$$
Then w(1−w)=−D/8, and Q=(2D,4D(2w−1)) is a second section. Under s↦−s the pivot stays fixed and Q goes to −Q. Both are nontorsion, so they are independent. The parameter of Q itself is w; the ratio w/v=(1−2s)/(4(s+1)) is not a cube.

The genus-four cover is
$$
 Y^3=-2(s^2+1/2)(s^2-1)(s^2-1/4).
$$
Define σ(s,Y)=(−s,Y), τ(s,Y)=(1/(2s),Y/(2s²)). They generate a Klein four group. The quotients by σ and τ have genus one and furnish the two degree-two maps belonging to P and Q. For σ the six fixed points lie above 0 and infinity; for τ they lie above s²=1/2. The product στ has two fixed branch points over s²=−1/2 and gives genus two. The full quotient has genus zero by Riemann–Hurwitz. The three quotient Jacobians yield a product isogeny by decomposing into the three nontrivial Klein-four characters.

Put U=Y/(s²+1/2), Z=s−1/(2s). The genus-two quotient by στ has
$$
 V^2=2(1-4U^3)(U^3+2),\qquad V=2Z(U^3+2).
$$
Over an algebraic closure it has a model y²=x⁶+c x³+1, c²=−49/8. The two reciprocal involutions give elliptic quartics y²=(x±2)(x³−3x+c), by using X=x+1/x in the original reciprocal model. Their j-invariants are the conjugate pair (−352256±372736√−2)/27, with nonintegral rational trace −704512/27. Hence neither is a CM elliptic curve, because singular moduli are algebraic integers. Their quotient maps give a splitting of the genus-two Jacobian, so it has no elliptic factor isogenous to E₀. It follows that P,Q span the rational rank.

They give the full free Z-basis. The degrees of the maps H→E₀ define a positive quadratic form on the free group; both P,Q have degree two and are orthogonal under σ. If a larger lattice existed, translate one of its nonzero cosets into the closed half-unit square in the P,Q basis. Its morphism degree would be at most 2((1/2)²+(1/2)²)=1. A genus-four curve has no nonconstant degree-one map to an elliptic curve. Torsion is the three rational flexes.

With T=(0,4D), the 3-descent classes α(P),α(Q),α(T) are [8Dv],[8Dw],[8D]. Their rows of valuations at s=1,−1,1/2,−1/2 modulo 3 are (2,2,1),(2,1,1),(1,2,1),(1,1,1). These rows have rank three. The full set of weight-compatible sections therefore consists of nP+aQ with n≡1 and a≡0 modulo 3, with no torsion translate. This is an infinite set on a rational weight of degree two with a genuinely independent direction.

For the eight natural admissible sections with (n,a)=(1,±3),(−2,0),(4,0),(−2,±3),(4,±3), exact polynomial factorization tested all 28 difference ratios. The minimum number of finite geometric branch points was 13. For P+3Q versus P−3Q it was 24. In each case a rational change of the parameter cannot turn the ratio into a cube. See quadratic_weight_sections.py and quadratic-weight-sections.log. This computation tests those 28 pairs. It does not classify pairs using arbitrary coefficients of this rank-two group.

C. L. Stewart and J. Top analyze a different highly symmetric quadratic-weight K3 in their paper *On ranks of twists of elliptic curves and power-free values of binary forms*, Journal of the American Mathematical Society 8 (1995), section 9, https://www.math.rug.nl/~top/StewartTop.pdf. Their rational rank is two, the geometric rank is six, and a third independent section in the displayed cubic-twist model needs a cubic extension of the constants. Their rank-three construction over rational constants uses a further base change. The explicit weight here and the branch-field bound were derived independently.

The congruence description of admissible sections includes the pivot itself: remove the coefficient pair `(n,a)=(1,0)` when enumerating nonpivot candidate columns.
