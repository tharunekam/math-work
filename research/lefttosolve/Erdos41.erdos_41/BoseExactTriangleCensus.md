# Exact affine Bose square-shift and three-column counts

Use the canonical off-shift tables and elliptic curves E_t of BoseEllipticShiftPeriods.md for odd q. An ordered pair of different columns identifies one off ratio λ, and an ordered triple identifies a pair of realized shift coordinates.

## Square shifts and the elliptic average

Two columns share a branch value precisely when λ is the square of a nontrivial true ratio. Distinct rational columns cannot share two geometric branch values, since their degree-two covers would be geometrically equivalent, excluded by the cubic Frobenius argument. Therefore a unique shared branch is rational. Infinity occurs in only one column, so here the common branch is a finite v and both monic quadratics are doubles. Conversely two doubles at one row give exactly this situation. Squares of directed nontrivial true ratios are distinct: if two true ratios differed by a sign, their normalized cross multiplication would give a quadratic with leading coefficient 2 vanishing at θ. Squaring cannot take a nontrivial true ratio into a true ratio or a scalar, by B₃ and the absence of degree-two elements in the cubic extension, respectively. This identifies precisely q(q−1) off ratios.

For such a shift the normalized common fiber product is a genus-zero curve (the three tame branch values have inertia two in the biquadratic extension). Its projective count is q+1. Outside the three branch values rational counts equal four times the joint splitting indicator, and only the point at infinity is removed in the affine v-count R. In particular q−3≤4R≤q+13, an absolute error at this entire family of shifts. At a fixed table t, each rational branch vertex of degree two yields just one unordered pair of columns, so the number of ordered overlapping pairs is |E_t(F)|−3: (N−1)/2 values of v have two distinct rational flags, and exactly one of them has a flag at u=∞. Summing also gives the identity

    Σ_t |E_t(F)| = q(q+2).

Directly, N_t=q+1+Σ_v χ(R_t(v)); the v=0 summands contribute q. For each v≠0 the sum over t is χ(−v³)Σ_x χ(g(x)), and summation over nonzero v cancels.

## Exact count inside a dependent triangle

When three selected column edges form a triangle, its three branch values a,b,c are rational and finite. The three discriminant polynomials at v are (v−a)(v−b), (v−b)(v−c), (v−c)(v−a), each multiplied by a nonzero square. Define

    ε_a=χ((a−b)(a−c)),   ε_b=χ((b−a)(b−c)),   ε_c=χ((c−a)(c−b)).

The common split row count is exactly (q+ε_a+ε_b+ε_c)/4, hence either ⌊q/4⌋ or ⌈q/4⌉. Away from a,b,c, all three character signs of v−a,v−b,v−c must agree. Their equality indicator is one quarter of one plus the three pair products. Each quadratic pair character sums to −1 over all v. Removing the branch inputs gives (q−6−Σε)/4 ordinary common rows. At the three branch inputs two quadratics have repeated roots and the remaining quadratic splits exactly when the corresponding ε equals +1, contributing (3+Σε)/2. The asserted identity follows.

## A twisted 3-isogeny between the two flex types

Suppose the characteristic is greater than three and there are two flex types. Add a scalar to θ to depress its cubic, preserving the original Bose cloud θ+F. Because the derivative has two distinct rational roots, write the depressed polynomial g=X³−3d²X+c with 0≠d∈F. The types are t=±2d by the flex equation −4g′(−t/2)=0. At either flex R_t(v)=(1+c₁v/2)²+c₃v³. After x=c₃v and Y=c₃y−(c₁/2)x−c₃ these curves take the Tate normal form

    E(a,b): Y²+a xY+bY=x³,

with (0,0) the distinguished 3-torsion point. A change of sign in Y on one of the equations gives the same a=−6d in both, with b=−4d³−2c and b′=−4d³+2c=a³/27−b. Both curves are nonsingular.

The quotient of E(a,b) by the marked 3-torsion subgroup has equation Y²+a xY+bY=x³−5abx−b(a³+7b). Its c₄,c₆ are a⁴+216ab and −a⁶+540a³b+5832b². For E(a,b′) the invariants are exactly these divided by 9 and by −27 respectively, by substitution of b′. Therefore its −3-quadratic twist is F-isomorphic to the quotient (in characteristic greater than three the short Weierstrass coefficients are determined by c₄,c₆). Isogenous curves over F have equal point counts. If −3 is square, the two flex curves have the same number of rational points. If −3 is nonsquare, the pair of counts sums to 2(q+1).

In particular for q≡2 modulo 3 and characteristic greater than three, the total number of enhanced ordered three-column configurations across the entire cloud is exactly 0 or 2(q−2). An irreducible depressed binomial X³+c is impossible since cubing is bijective, so there are zero or two flex roots. With two roots, −3 is nonsquare (there are no nontrivial cube roots of unity), and the earlier census Σ_t(N_t−3) gives 2(q−2). The finite verifier checks the exact triangle counts, elliptic averages, total square-shift count, flex criterion and twisted point-count relation over every depressed irreducible cubic through p=31, together with all irreducible cubics at p=3.

The quotient formula is the Vélu 3-isogeny in Tate normal form; see [Castryck, Decru and Vercauteren, Radical Isogenies](https://eprint.iacr.org/2020/1108.pdf). The nonsingular reduction subgroup used in the preceding period note is treated in [Silverman, The Arithmetic of Elliptic Curves, VII §2](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=204). These finite identities do not settle the unrestricted integer problem.
