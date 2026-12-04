# Rational Fermat ranks from the Galois orbits of branch places

Let D(t) be a noncube rational function over Q whose geometric Kummer cover C:w³=D(t) is connected. Let B be the geometric branch places on the rational t-line (including infinity when appropriate), e_b∈{1,2} the valuation of D modulo three at b, K=Q(ω), and G the finite Galois image over K on B. Fix any nonzero δ∈Q. Consider the rational group of the direct Fermat gap v³−l³=δD(t), with the rational infinity flex as origin. Write m for its rank. No positivity, trace, bielliptic structure, height bounds or rational branch point are assumed.

Let s count the G-orbits on B, and let ε equal 1 if any orbit size is nonzero modulo three and 0 otherwise. Let T be the F₃-space of characters G→(F₃,+) that vanish on the stabilizer of every point of B. Then
[
       m\ \le\ s-1-\epsilon+\dim_{\mathbb F_3} T .
]
If ε=1 then T=0 and m≤s−2. In particular an axis with rank at least two and a rational branch place must have at least four branch factors over K. For (4,1) the unique exponent-two place is rational and may be placed at infinity. At least three K-orbits on the four finite roots are then required, leaving only four split roots or a single nonsplit quadratic over K. Normality over Q gives the two rational quadratic factors of quartic_branch_fields.md. The all-degree theorem also applies independently to each axis of a mixed-trace family whenever two independent source maps are required by primitive_cyclic_gaps.md.

## The branch module for arbitrary signatures

Over the algebraic closure let P_b be the unique point over b. The norm relation to the genus-zero quotient makes 1+σ+σ² vanish on J=Jac(C), where σ acts by w↦ωw. Thus π=1−σ is an Eisenstein integer endomorphism, with π² equal to three times a unit. Riemann–Hurwitz gives g(C)=|B|−2, so J[π] has order 3^(|B|−2). Let M=F₃^B and M₀ its subspace of coordinate sum zero. Degree-zero integral divisors on the P_b induce a map M₀→J[π]. Indeed choose degree-zero lifts of the coefficients; different lifts change the divisor by sums of 3(P_b−P_c), which are principal by pullback of functions on the t-line. Each P_b is fixed by σ. If such a divisor is principal, its defining function has invariant divisor and is an eigenfunction of σ. It is wᵏR(t), so its valuations at these points are congruent to k e_b modulo three. Since e∈M₀ by degree of the rational function divisor, this shows that the kernel has dimension at most one. Comparing the known sizes then shows the kernel is precisely the line spanned by e and the map is onto. All constructions commute with Galois over K. In particular
[
                       J[π]\simeq V=M₀/\langle e\rangle .
]

## A common fixed space of dimension at least the rank

A rational section corresponds, after dividing l,v by w, to a Q-morphism to Eδ with the action α scaling both affine coordinates by ω⁻¹. A constant equivariant rational morphism must be O. Passing to the induced homomorphisms J→Eδ is injective on this group, since zero induced homomorphism means a constant map. This argument does not require an Abel–Jacobi base point rational on C. All induced homomorphisms are equivariant. For m independent sections the resulting map J→Eδ^m is surjective. Otherwise a proper image abelian subvariety of Eδ^m has a nonzero Q-defined annihilating homomorphism to Eδ, by Poincaré reducibility and the fact End_Q(Eδ)=Z. It would give an integral dependence on the original homomorphisms. The σ-invariant Jacobian polarization provides a stable orthogonal complement to the connected kernel; it is isogenous equivariantly over Q to Eδ^m.

In the rational 3-adic Tate module of J consider the m-dimensional Q₃(ω)-space contributed by that complementary abelian subvariety. Its intersection with the actual integral Tate module is a saturated lattice over the discrete valuation ring Z₃[ω]. The lattice is stable under G_K. Each g∈G_K acts there by a scalar r(g) identical on all m coordinates, since the factor Eδ^m is a product of m copies of the same G_K-equivariant representation, with all complex multiplication defined over K. The scalar is integral and congruent to 1 modulo π, since Eδ[1−α] is precisely the three infinity flexes, all K-rational. Modulo π the saturated lattice therefore injects as a pointwise fixed m-dimensional subspace of J[π]. Indeed T₃J/3≅J[3], and multiplication by π identifies its further quotient modulo π with J[π]. This proves m≤dim V^G and accommodates isogenies of degree divisible by three.

## Counting fixed classes

A G-fixed class in V can be lifted to x∈M₀ satisfying g x−x=k(g)e for a character k:G→F₃. Each stabilizer vanishes under k, since evaluating at its fixed coordinate yields zero on the left and e_b≠0. For k=0 the lifts are orbit-constant: the single degree condition has rank ε on F₃^s. Dividing by the line of e gives dimension s−ε−1 for the kernel of the map to T.

This map onto T is surjective. Given a nonzero k in T, fix a base point in every orbit and assign the coordinate of its g-translate to −k(g)e_b. This is independent of the chosen representative by the stabilizer condition and has gx−x=k(g)e. On each orbit, k assumes the three values equally often, so the coordinate sum vanishes in F₃. It thus gives an element of M₀ lifting k, as needed. If any orbit degree is prime to three, a nonzero k is already impossible: a stabilizer in the index-three kernel would force every orbit degree to be divisible by three. This completes the dimension formula.
