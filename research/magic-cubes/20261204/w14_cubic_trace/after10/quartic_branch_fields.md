# Splitting fields of any quartic gap with two Fermat directions

Let f∈Q[t] be a separable quartic, C the smooth compactification of w³=f(t), and Eδ the direct Fermat v³−l³=δ with its rational infinity origin, where δ∈Q×. Give C the deck action w↦ωw and Eδ the corresponding action (l,v)↦(ω⁻¹l,ω⁻¹v). If there are two independent equivariant Q-morphisms C→Eδ, then f is a product of **two rational quadratics, one of which splits over Q(√−3)**. Reducible quadratics are allowed. Over Q(√−3), the four roots either all split or the only Galois permutation is a single transposition.

This applies to nonbielliptic quartics as well. In combination with primitive_cyclic_gaps.md it is a necessary condition for any quartic (4,1) axis of a positive-nondegenerate projectively varying mixed-trace rational family. The conclusion allows new quartics with the indicated splitting. It concerns the splitting of the finite roots after the unique exponent-two branch place is taken to infinity. That place is rational by uniqueness. Removing rational cubes and adjusting the constant gives a separable quartic polynomial up to scaling.

## The branch representation

Put K=Q(ω) and let σ act on J=Jac(C). The map C→C/μ₃ has quotient P¹, so 1+σ+σ² vanishes on J by the norm relation. Thus Z[ω] acts via ω↦σ. Put π=1−ω. Since π² is 3 times a unit and dim J=3, the kernel J[π] has size 27. The single point at infinity is rational. For the finite roots αᵢ of f write Pᵢ=(αᵢ,0). The classes Pᵢ−∞ are killed by π and by three. Their sum is zero by the divisor of w. There are no further relations over F₃ except multiples of this one: if a linear combination is principal, its defining function has σ-invariant divisor and is an eigenfunction, of the form wᵏR(t). Its valuations at all four Pᵢ are congruent to k modulo three. Consequently the four classes exhibit the entire module, with its natural Galois action:
[
 J[π]\ cong\ \mathbb F_3^4/\mathbb F_3(1,1,1,1).
]
The root permutation group acts faithfully on this quotient, since a nonzero difference of two standard basis vectors cannot be a constant four-vector.

## The quadratic minimal polynomial

The two morphisms send infinity to the only rational infinity flex O. Their homomorphisms J→Eδ are independent on differentials: proportional Q-rational differentials of Q-maps have rational proportionality and hence would give an integral relation up to an equivariant rational constant, which can only be O. Thus J→Eδ² is onto. Its connected kernel F is an elliptic curve over Q stable under μ₃. The norm relation shows that σ acts nontrivially there, so F too has j=0. The canonical polarization is invariant under σ. The orthogonal complement of F is therefore σ-stable and maps isogenously and equivariantly to Eδ². This gives a μ₃-equivariant Q-isogeny decomposition up to isogeny.

On the integral 3-adic Tate module the ring Z₃[ω] acts; it is a discrete valuation ring and the module is free of rank three over it. Over K all the Galois operators commute with this ring action. On the rational Tate module the preceding isogeny identifies each g∈Gal(Qbar/K) with scalars r(g),r(g),s(g) on three one-dimensional Q₃(ω)-spaces. Both scalars are integral units, as follows from the respective elliptic factor lattices. The scalar r(g) reduces to 1 modulo π because Eδ[1−α] consists of the three infinity flexes, all rational over K. The third scalar reduces to either 1 or −1.

Therefore the action on J[π] has characteristic polynomial (X−1)²(X−s̄) and is annihilated by (X−1)(X−s̄). This conclusion allows isogeny degree divisible by three. Indeed the monic quadratic already annihilates the rational Tate module and therefore the actual integral lattice, and its determinant polynomial is also independent of the lattice. Reduction modulo π gives the assertions. To identify this reduction with J[π], use T₃J/3≅J[3], then multiplication by π, since 3 is π² times a unit. Commutativity of the full Galois action on the rational Tate module also carries to the integral lattice and to J[π]. All these statements concern Gal(Qbar/K), where π commutes with Galois; no semisimplification across complex conjugation is used.

## The permutation conclusion

A double transposition on the three-dimensional quotient has eigenvalues 1,−1,−1, forbidden by the characteristic polynomial. A four-cycle has the three nontrivial fourth roots as eigenvalues, also forbidden. A 3-cycle restricts the four-dimensional permutation module to its regular three-dimensional cyclic permutation module plus a trivial line. The vector (1,1,1,1) projects nontrivially to the latter, so the quotient is the regular module. In characteristic three its minimal polynomial is (X−1)³, contradicting the monic quadratic annihilator. This leaves just identities and single transpositions. An abelian permutation group with this property contains at most one transposition: different commuting transpositions would be disjoint and their product a double transposition.

If the image over K is trivial, the whole quartic splits over K and its roots can be partitioned into two rational degree-two divisors by collecting Galois orbits. If it is generated by a transposition, its fixed pair of roots forms a Gal(Qbar/Q)-stable set by normality of Gal(Qbar/K), and both of those roots lie in K. The complementary pair is likewise stable. This gives the asserted factorization. In particular irreducible quartics and rational-linear times irreducible-cubic quartics are entirely excluded.

After a rational affine change of t, a conjugate pair splitting in K can be sent either to ±1 when both roots are rational, or to ±√−3 when the two are quadratic conjugates. Up to the leading scalar, all eligible quartics therefore belong to
[
 (t²-c)(t²+A t+B),\qquad c\in\{1,-3\},\quad A,B\in\mathbb Q.
]
This necessary branch condition is compatible with both explicit rank-two Picard twists. It does not assert that every indicated quartic has rank two.
