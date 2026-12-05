# The exceptional five exponents determine one projective cubic model over all fields

Put p=10716061, L=p²+p+1=114833974071783, and S={0,1,4,14,33}. Let k be any field, θ a nonzero element of any extension, and suppose [k(θ):k]≥3. Then all the powers θ^s for s∈S belong to the k-plane span(1,θ) **if and only if** the following hold.

* The field k has characteristic p and does not contain the cubic constant field ℱ_(p³).
* Up to multiplication by k×, θ is a root of the irreducible constant-field cubic Z³−Z²+Z−1606226 over ℱ_p.

In this case θ has degree exactly three over k. The complete set E of integer exponents j for which θ^j belongs to the plane is periodic modulo L and is one classical Singer perfect difference set with parameters (L,p+1,1). It is exactly the exceptional set from [LogLineDecoderConductor.md](LogLineDecoderConductor.md). Thus every nonzero residue modulo L is a difference of exactly one ordered pair of its exponents, and exactly p+1 of the L residues fail to complete the integral decoder. Exponent 54 is outside E, so the six exponents {0,1,4,14,33,54} cannot all lie on such a projective line in any degree at least three.

For finite fields k=ℱ_q the five exponents are possible precisely for q=p^a with 3∤a, allowing nonprimitive projective generators. A generator of the entire projective cubic group is possible only for q=p. Its normalized projective exponent set is then unique. These are degree-three projective lines, traditionally used in a B₂ construction. Cubic affine lines and degree-four projective B₃ constructions are distinct models.

## Conjugate ratios reduce the problem to the integral equalizer

Because θ⁴ lies in span(1,θ), the algebraic degree is at most four. If the cubic minimal polynomial is inseparable, the characteristic is three and θ³ belongs to k. Then θ¹⁴=(θ³)^4 θ² forces θ² into span(1,θ), contradiction. For an inseparable quartic, its monic minimal polynomial must be Z⁴−bZ−a. Its derivative forces characteristic two and b=0. Now θ¹⁴=(θ⁴)^3 θ² gives the same contradiction.

Suppose therefore that the generator is separable, and let x₀ be one of its conjugates in a splitting field. For each other conjugate y, use the ratio r=y/x₀, which differs from 1. If θ^j=a_j+b_jθ with a_j,b_j∈k, then

    R_j(r) = (r^j−1)/(r−1) = b_j x₀^(1−j).

Thus all the distinct ratios have identical R₄,R₁₄,R₃₃. The [exact equalizer](LogLineDecoderConductor.md) determines every pair of distinct elements with that property over every field. To see this directly, pℤ[X] lies inside the generated slope ring A, so equality at two arguments r,s forces characteristic p. Its conductor is (p,m₁m₂). If the conductor polynomial h=m₁m₂ does not vanish at r, the two elements h and Xh of A force r=s. Hence both are roots of m₁m₂. Their equal T-values identify the same embedding of ℱ_(p³), and they must be the two distinct elements α,β of the exceptional fibre for that embedding. There are at most two distinct ratios. This excludes degree four for S, and the full six-site decoder excludes even two distinct ratios.

## The cubic and its converse

Use the explicit field k₀=ℱ_p[t]/J and elements α,β from the conductor calculation. In it

    β = α^(−p),
    w = (1+α+β)^(−1) = 4165525 + 7294399t + 3688988t²,
    w^p = βw,     w^(p²) = αw.

The three w-values have elementary symmetric coefficients 1,1,1606226. Their monic minimal polynomial is the cubic in the theorem. For any allowed cubic θ the conjugates are x₀, αx₀, βx₀ for some embedding of k₀. In particular its trace is x₀(1+α+β)≠0. Dividing by the trace identifies θ with a conjugate of w. Since w generates the cubic constant field, k∩ℱ_(p³)=ℱ_p and k cannot contain all of ℱ_(p³).

Conversely the constant-field extension ℱ_(p³)/ℱ_p is cyclic of prime degree, so the displayed cubic stays irreducible over any field k of characteristic p not containing its splitting field. Modulo that cubic, w⁴=1606226+1606225w, w¹⁴=4220216+8077560w, and w³³=10064155+8471347w. Its 54th power has nonzero quadratic coefficient 10583026. Scaling w by an element of k× preserves the plane membership of all its powers.

A power w^j lies in the plane if and only if the three points (x,x^j), for x ranging over its three conjugates, are collinear. Interpolating in degree at most two shows this condition is precisely the vanishing of the quadratic coefficient of w^j. By normalizing the coordinate differences at one conjugate, the same condition is R_j(α)=R_j(β). This proves both the description of the exponents and its invariance under further base field extensions preserving the cubic degree.

## Exact Singer set and density of successful sixth sites

The three nonzero field elements α, β, α/β all have order L. Write c=(β−1)/(α−1), d=1−c. For u=α^j, the exceptional equation is

    u^(−p) = c u+d,      or     c u^(p+1) + d u^p − 1 = 0.

Both coefficients are nonzero. The p+1 roots of this polynomial are distinct since the derivative is cu^p and zero is not a root. For any root in an algebraic closure,

    u^(1+p+p²) = u/[c^p+d^(p+1)+d^p c u].

Direct reduction gives c^p+d^(p+1)=0 and d^p c=1. Alternatively these follow by substituting the two different norm-one roots u=1,α. Thus every root belongs to the order-L group generated by α. There are exactly p+1 exceptional exponent classes. The sum-and-product argument in the conductor note gives the modular Sidon property. As p(p+1)=L−1, all nonzero differences occur exactly once.

For the usual projective interpretation set u^(−1)=z^(p−1). The equation becomes z^(p²)−d z^p−c z=0. Its nonzero roots modulo ℱ_p× are precisely the points of a projective line. Equivalently the exponent set is just the line through 1,w in the projectivization of the three-dimensional space ℱ_(p³); the projective order of w is L because w^(p−1)=β has order L. Over ℱ_(p^a) not containing ℱ_(p³), the order remains L by the intersection of these two fields. Since the full group order q²+q+1 is strictly increasing with q, only q=p yields a primitive projective generator.

Every j>99 gives a true B₃ extension of the five-site row. Their exact natural density of integral decoder completions is therefore 1−(p+1)/(p²+p+1).

The [replay](verify_five_log_line.mjs) verifies the inverse-Frobenius identity, cubic, trace normalization, five projective memberships and exact failure at 54. The [native certificate](receipts/five-log-line-singer.json) records the field data. This determines one obstruction family and does not settle the unrestricted growth of integer B₃ sequences.

## The exact first continuation

The next nonnegative exponent after 33 on the unique projective model is **24,368,045**. Thus the smallest rank-six cubic price with this prescribed five-site opening in a single projective chart of degree at least three is 24,368,045/216. Its unrestricted ordinary integer B₃ extension first succeeds at 54. Every extension beyond 99 preserves the original row’s B₃ property, so the projective bound is attained even when ordinary B₃ is also required.

The [two-algorithm replay](verify_five_projective_gap.js) tests the entire interval [0,24368045]. In the basis 1,w,w², multiplication by w maps (a,b,c) to (1606226c,a−c,b+c) modulo p. The first traversal retains precisely the states with c=0. The independent block traversal writes j=4937m+r, computes every baby power by binary exponentiation and advances the giant powers with full polynomial multiplication over ℱ_p. For giant (A,B,C), the test for baby (a,b,c) is Ca+(B+C)b+(A+B)c=0 modulo p. Both algorithms produce the same six hits, and the [receipt](receipts/five-projective-first-gap.json) records both lists. All scalar products used with the ECMAScript numeric type stay below 2⁵³; the field power routine uses BigInt.
