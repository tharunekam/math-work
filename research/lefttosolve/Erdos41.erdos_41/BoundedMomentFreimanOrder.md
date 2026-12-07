# Bounded integral Freiman order in every extension field

For every h≥2 there is a fixed integer s_h, independent of the characteristic and extension degree, such that the universal integral Freiman-s_h group of the h-dimensional moment curve Γ_h over any F_{p^n} with p>h+1 is canonically ℤ⊕(F_{p^n},+)^h. One explicit choice is

    s_h = 4·2^h·(h+1)!.

Only two parameter-affine orbits of padded s_h-term relations are needed. In the congruence classes of [TraceMomentFreimanOrder.md](TraceMomentFreimanOrder.md) the much smaller optimal value h+1 already suffices. The new construction removes the congruence restriction.

For j=0,…,h put

    c_j = h! [X²] ∏_{0≤u≤h,u≠j}(X−u)/(j−u).

These integers exist because the denominator is ±j!(h−j)!, a divisor of h!. Lagrange interpolation on integer arguments gives Σ_j c_j j^k=h! for k=2 and zero for every other k between 0 and h. The sum of their absolute values is at most 2^h(h+1)!: the absolute coefficient of X² in each numerator is at most ∏_{u≠j}(1+u)≤(h+1)!, and h!/|∏(j−u)|=binom(h,j).

Take the cubic [unit-circle template](MomentFreimanFourGroup.md), with signed coefficients ρ_x. In an extension of degree greater than one, choose its unit-circle point generating the field jointly in its two coordinates, as in that proof. Form the signed list of parameters jx with multiplicity c_jρ_x, combining repetitions. Its kth signed sum on Γ_h is (Σ_j c_j j^k)(Σ_x ρ_x x^k). All vanish for 1≤k≤h: only k=2 survives the projector, and the circle template preserves that moment. Positive and negative list lengths are equal and at most 4Σ|c_j|, hence at most s_h. Since j is in the prime field, j^{1+p^v}=j². At every genuinely mixed degree 1+p^v, 0<v<n, the projected relation still has discrepancy h! times the nonzero discrepancy of the circle template. Taking Frobenius powers detects all degrees p^i+p^j with i≠j. In a prime field there are no mixed degrees to detect and this orbit can be omitted.

For the other orbit, use the order-(h+1) finite difference on the prime line, with coefficients (−1)^{h+1−i}binom(h+1,i) at i=0,…,h+1. Its signed moments through h vanish, and the (h+1)st equals (h+1)!≠0. It has 2^h sites counted with multiplicity on each side, and its endpoint coefficient is ±1. Pad both template equalities to s_h by the same positions if necessary.

For functions to F_q preserving these affine orbits, monomial extraction and digit shadows now exclude every exponent with two nonzero base-p digits, and every exponent with a digit larger than h. Exactly 1+hn scalar monomials remain. Prime-line averaging of the second orbit kills p times any integral difference. The argument of the [trace-template proof](TraceMomentFreimanOrder.md) therefore gives ℤ⊕(F_q,+)^h, including surjectivity by Vandermonde isolation and mixed finite differences. All template bounds concern the lengths of the equal sums, including repetitions.
