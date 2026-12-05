# Positive rational exponents with numerator and denominator opposite modulo four

Let q=2ᵐ, let a<b be coprime positive odd integers, and suppose both are units modulo q²−1. If a and b have different residues modulo four, set K=a(b−1)/2. Whenever **q≥32K⁶**, every positive integer d≡a/b modulo q²−1 has a six-input derivative fibre in GF(q²). The reciprocal exponent b/a is excluded as well, since inverting a permutation preserves its differential uniformity. In particular for each fixed odd integer b≡3 modulo four the power xᵇ eventually has uniformity greater than four in every even dimension in which it is a permutation. The case 3|b admits no such dimension. These are sufficient conditions within the A401119 exclusion problem.

## A rational function of one pair parameter

Use the polynomials Hⱼ from the [negative rational-power proof](NEGATIVE-RATIONAL-EXPONENTS.md), defined by wʲ+w⁻ʲ=tHⱼ(t)² with t=w+w⁻¹. Write x=uᵇ, x+1=vᵇ and w=v/u away from the two endpoints. Then x=1/(1+wᵇ). Raising the derivative y=uᵃ+vᵃ to its b-th power gives

    yᵇ = (1+wᵃ)ᵇ/(1+wᵇ)ᵃ = R(t),
    R(t) = tʰ Hₐ(t)ᵇ / H_b(t)ᵃ,           h=(b−a)/2.

The second identity follows by squaring each side and applying the defining Hⱼ identities. The numerator and denominator of R are coprime because gcd(a,b)=1. They are monic of the same degree K, so R(∞)=1. The cover is separable because the zero t=0 has odd multiplicity h. At every nonzero zero the ramification index is b, and these zeros are precisely ζ+ζ⁻¹ as ζ ranges over nontrivial a-th roots of unity modulo inversion.

Two rational points lie above 1. Besides infinity, t=1 gives that value: take w a primitive cube root. Since 3 divides q²−1, both a and b are coprime to 3. Then Hₐ(1)=H_b(1)=1, as wʲ+w⁻ʲ=1 for j coprime to 3. The only rational point above 0 is t=0. Indeed a rational ζ+ζ⁻¹ would force q-th powering to fix or invert ζ; then ζ would have order dividing q²−1, contrary to gcd(a,q²−1)=1. All local extensions above 0 are tame of odd index h or b.

## Two local Frobenius averages force three fixed roots

Let G be the geometric monodromy on the K generic roots of R(t)=z. The arithmetic Frobenius coset C consists of the arithmetic permutations inducing q-th powering on the constants. Transitivity of G gives average fixed-root count one on C. Its second factorial moment, the average number of fixed **ordered distinct pairs**, is the number of Frobenius-stable G-orbits on those pairs. This follows by counting gσ(y)=y on each G-orbit for a representative σ: a stable orbit contributes exactly one and every other orbit contributes zero. In particular the second factorial moment is a nonnegative integer.

At a rational value z₀, choose one geometric place of the splitting field above it. Its inertia subgroup I lies in G. One may choose a q-Frobenius lift σ preserving the place: compose an arbitrary lift with a geometric automorphism taking its image place back to the chosen one. The I-orbits of generic sheets are the geometric points above z₀; σ permutes these as their residue-field Frobenius. Therefore the average number of fixed sheets over σI equals the number of rational points in the fibre of R at z₀. This is the same elementary count on I-orbits and remains valid in the presence of wild ramification.

At z₀=1 the local average is at least two. Thus some permutation in C fixes an ordered distinct pair. The global second factorial moment is a positive integer and is at least one. At z₀=0 the local average is one. Here the group I has odd order because the local splitting field is a compositum of tame extensions of odd degrees over closed residue constants. The sum of fixed counts over σI is therefore odd, so at least one element of C fixes an odd number of roots. Writing F for the fixed-root count, we have average F(F−2)≥0. An odd fixed count is either already at least three or equals one; a contribution F(F−2)=−1 then requires a positive contribution elsewhere. In either case some element fixes an ordered triple of distinct roots.

The geometric orbit of that triple gives a curve component defined and geometrically integral over GF(q). This uses only the arithmetic stability of the chosen orbit. The proof applies as soon as the stated arithmetic hypotheses hold. In particular, the apparently degenerate K=1 pair (a,b)=(1,3) cannot have both exponents invertible.

## The six inputs

Apply the two compositum genus estimates in [the triple-curve argument](ALL-NEGATIVE-EXPONENTS.md) to this separable degree-K rational map. The degree of an ordered distinct pair over either rational coordinate is at most K−1, giving pair-field genus ≤(K−2)². Adding the third coordinate gives index at most K−2 over the pair field and at most (K−1)(K−2) over the third-coordinate field, hence genus <2K³. The component has degree at most K(K−1)(K−2). Riemann–Hurwitz bounds the number of branch values by 2K−2; removing these together with z=0,∞ and z=1 costs at most (2K+1)K(K−1)(K−2)<3K⁴ points. Removing z=1 in particular excludes t=∞. If q≥32K⁶, Hasse–Weil yields more than 3K⁴ rational points on the smooth projective component. Three distinct nonzero finite t∈GF(q) therefore take a common nonzero finite value. [H. Stichtenoth, *Algebraic Function Fields and Codes*, Theorem 3.11.3, Riemann–Hurwitz and the Hasse–Weil bound](https://doi.org/10.1007/978-3-540-76878-4).

Each t gives two reciprocal roots of W²+tW+1 in GF(q²). A denominator in the formula for yᵇ cannot vanish, as the chosen value is finite and the numerator and denominator of R are coprime. The two roots give the translate pair x=1/(1+wᵇ), x+1. Distinct t give disjoint pairs by invertibility of the b-th power. All six have the same derivative because their b-th powers agree. For the reciprocal exponent, the bijection x↦xᵈ takes solutions at increment one and a fixed nonzero output difference to solutions for the inverse permutation, exchanging input and output differences.

The companion `positive-pair-check.py` independently verifies the folded rational map, its two distinguished fibres and the original derivative in 56 choices of exponent and ambient field, with 258,736 direct input evaluations. It also reconstructs six distinct inputs in all 178 good half-field output fibres where the small tests detect a triple.
