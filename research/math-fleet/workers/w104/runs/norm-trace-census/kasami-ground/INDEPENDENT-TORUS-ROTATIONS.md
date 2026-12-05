# A fixed torus power and an independently rotating four-input ground power

Fix an odd positive integer u>1 and an odd D≥3 outside the Gold and Kasami sequences. For all sufficiently large half-degrees m, and every 1≤a<m, every positive ambient exponent d satisfying

    d ≡ u mod 2^m+1,        d ≡ 2^a D mod 2^m−1

has differential uniformity at least six on GF(2^(2m)). No permutation hypothesis is required. The midpoint proof also works for any fixed four-input component defined over GF2 and unramified above ground output zero. The case a=0 for u>1 is outside the theorem; for u=D it includes the fixed integer ambient power itself. For u=1 the earlier theorem covers all rotations including a=0. Negative torus u is equivalent to its positive opposite by q-Frobenius, which preserves the ground residue.

## Ground and conic inputs

Write q=2^m, K=GF(q), L=GF(q²), b=2^aD mod q−1, and 2h=b−u mod q−1. The ambient power is x^u N(x)^h. Define P_u(T) by x^u+(x+1)^u=P_u(x²+x), so P₁=1, P₂=1 and P_(i+2)=P_(i+1)+T P_i. For u odd>1 this polynomial has degree (u−1)/2, constant one, and all roots simple. In fact the preimage in the x-line of its zeros has u−1 distinct elements indexed by the nonidentity u-th roots of unity, and x²+x has simple fibres. Put R(t)=t^u/P_u(t)^2. Its only zero is 0, of odd order u; each finite pole has order two, there is at least one such pole and it is nonzero, and infinity is a simple pole. Its derivative t^(u−1)/P_u(t)^2 shows that its only branch values lie in {0,∞}.

Use the binary-defined curve C of genuine ground four-input collisions from NONEXCEPTIONAL-ALL-ROTATIONS.md, with y=F_D(x)=F_D(x′); its degree over the y-line and genus are fixed and its zero fibre is unramified. At an actual point of its proper open C° there are four ground inputs at y^(2^a). If s∈K× has absolute trace one, the two roots of ξ²+ξ=s² in L outside K have the same relative norm s². Their common ambient output equals s^(b−u)P_u(s)^2. Consequently the required equation for s and a C°-point is

    (s^D/y)^(2^a) = R(s).

This construction does not require inversion of b−u in the multiplicative group.

## One-dimensional tails

For a≥1 and s=t^(2^a) the equation becomes y=G(t)=t^(2^aD−u)P_u(t)^2; alternatively keep t=s and obtain y=G(t)=t^(D−u v)P_u(t)^(2v), with v=2^(m−a)≥2. Either has derivative equal to its nonzero constant-in-characteristic-two exponent of t times G(t)/t; the t exponents are odd. All finite and infinite ramification lies above 0,∞. The order of pole at infinity in the first model is e∞=2^aD−1>1, and in the second model, infinity is a pole of order e∞=D−v>1 if D>v, or a zero if D<v. Positive e∞=1 would make D a Gold number. Every finite pole, when present, is located at 0 and is tame. At finite zeros of P_u ramification can be wild but their branch value is zero.

Consider the geometrically connected extension over the rational t-line z²+z=t+η with η of trace one in K. Its normal closure over k(y), with k algebraically closed, can only ramify above zero and infinity. At target infinity its maximum upper wild break is strictly less than one. More explicitly all poles of G are tame; after taking the common tame completion of their indices, of degree E, a sheet tending to finite t contributes no wild ramification to the AS equation. A sheet near t=∞ contributes at most a pole of odd order E/e∞ in that completion, hence upper break ≤1/e∞ relative to the y-base. The maximum bound is preserved by compositum of all Galois conjugates; if t=∞ is a zero of G the entire closure is tame at target infinity.

The normal closure of k(C)/k(y) is unramified at zero, so the intersection of the two normal closures is unramified except possibly at infinity with maximal upper break b<1 there. Such a one-point geometric Galois cover is trivial. For a nontrivial local inertia group of size e the normalized different satisfies δ/e≤(1−1/e)+b(1−1/e)<2−2/e, by the upper filtration formula; this contradicts the global Riemann–Hurwitz lower bound δ/e≥2−2/|G|. This yields geometric disjointness. The fibre product of C and the rational z-line over y=G(z²+z+η) is therefore geometrically integral. Its genus is O_D,u(deg G), either by Castelnuovo–Severi or by adjunction for the fibre product in C×P¹. In the latter proof its divisor class has bidegree (deg y,2 deg G) on the product with smooth C; passing to the normalization can only lower arithmetic genus. Over the finitely many deleted base points at most O_D,u(deg G) points are lost. Hasse–Weil gives a good point when 2^(m/2)≥L_D,u(deg G+1). The degrees in the two models are respectively O_D,u(2^a) and O_D,u(2^(m−a)), so these tails handle all but a bounded central strip around m/2.

## Geometric independence at the midpoint

Write m=2p+e₀, k=2^e₀, τ=2^(p+e₀), a=p+c. Let A=D·2^max(c,0), B=2^max(−c,0), and s=t^(2^max(c,0)), so t^A=y R(t^τ)^B. The split surface has independent labels P₁,P₂∈C°, yᵢ=y(Pᵢ), and parameters t₁,t₂ with

    y₁=t₁^A/R(t₂)^B,       y₂=t₂^A/R(t₁)^(kB).

Exclude zero, infinity and the poles of R for the two t coordinates. To see geometric integrality, first treat t₂ as a transcendental parameter and algebraically close k(t₂). The two ground covers are pulled back separately to the t₁-line, along the indicated rational functions. Both are connected. Discard harmless pure Frobenius factors, which has no effect on étale covers or branch loci. The first base change is monomial; its Galois closure is tame at infinity and can branch only at target zero and infinity. For the second base change use 1/R(t₁), whose only pole is 0 of tame order u. Its Galois closure likewise is tame at target infinity and branches only over 0 and infinity. Since the ground normal closure is unramified above zero, in either case the common normal subcover is tame and can ramify at only one point, hence is trivial.

These two pulled-back ground normal closures have disjoint branch loci on the t₁-line. At t₁=0 the first ground label has y₁=0, an unramified ground value; at infinity y₂=0, and likewise at any finite pole of R(t₁). A common branch point at any remaining t₁ would yield nonzero constant ground branch values β,γ such that

    t₁^A=β R(t₂)^B,      R(t₁)^(kB)=t₂^A/γ.

Take a valuation of the t₂-line at any finite nonzero pole of R(t₂), extended to the algebraic field containing t₁. The first identity forces t₁ to have a pole. Since R has a pole at infinity the left of the second identity then has a pole, but its right side is a unit. This contradicts a common branch. The two closures are thus disjoint, since P¹ has no nontrivial finite geometric étale cover. Geometric generic integrality over t₂ follows. Flatness of the two ground finite covers on a suitable nonempty open, or simply the closure of the unique generic component, supplies the geometrically irreducible surface dominating the (t₁,t₂)-plane.

The AS classes of t₁,t₂,t₁+t₂ are nontrivial. At t₁=∞ the second pullback is unramified. The first becomes the constant curve T^A=y₁ by t₁=αT, α^A=R(t₂)^B. The constant α is transcendental over k. Expand T at a pole on its constant smooth normalization. The reduction of the principal part of αT at each odd pole order has coefficients in distinct α^(1/2^i) for distinct original two-adic valuations i. Hence a pole survives. Passing to the second, unramified pullback does not affect this local obstruction. This also proves the claim for t₁+t₂ since t₂ is in the enlarged constant field. Exchanging the roles gives the corresponding proof for t₂: over k(t₁) its own ground map is t₂^A/R(t₁)^(kB), and the other t₂-map is unramified from the ground component at t₂=∞.

For even m descend the interchanged labels to GF(2^p) and add w²+w=t₁+t₂+η with η of ground trace one. Lang–Weil gives the desired specialization. For odd m add both wᵢ²+wᵢ=tᵢ+1; their independence gives geometric integrality. The binary map θ swapping the complete labels and squaring the former first is an endomorphism, with θ² equal to Frobenius. The component dominating the parameter plane is unique and preserved by θ. The transpose graph and Shuddhodan–Varshavsky Corollary 0.7 give a true fixed point of Fr₂^pθ for each sufficiently large p, exactly as in NONEXCEPTIONAL-ALL-ROTATIONS.md. It gives t₂=t₁^τ, an actual C°-point, and absolute trace one for t₁. The finite set of central c and both parities now give a simultaneous cutoff.

The companion Node program verifies the original physical exponentiation identities on 40,320 trace-one parameters in 120 small cases. It explicitly verifies six distinct words in 87 cases (52 of the 74 unit cases); the remaining small cases do not assert absolute nonexistence of other witnesses and are not used by the asymptotic proof.
