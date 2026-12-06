# Order of 3 modulo quartic values at smooth arguments

Let P be a nonconstant polynomial with integer coefficients and degree m. Write L=1+‖P‖₁⁴. If P is not a monomial of the form ±3ʰXᵐ for an integer h≥0, then for every integer a≥1 with x=3ᵃ≥2(1+L), the order d of 3 modulo P(x)⁴+1 satisfies

    d ≥ a ((a log(3)/2 − 2 log(2))/log L − 1/2).

Thus d grows at least quadratically in a, with an effective constant depending only on P. For P=±3ʰXᵐ the exact order is 8(h+ma).

## The order and the resultant

Set F=P⁴+1 and N=F(x). The order exists since 3 never divides k⁴+1. Every complex root of F has modulus ≤1+L by the coefficient bound and the integer leading coefficient. The same bound works for P. Consequently |P(x)|≥(x/2)ᵐ for x in the stated range. Since N divides 3ᵈ−1 and N>√x, d>a/2. Take a nearest integer t to d/a, choosing either in a tie when both are positive. Then t≥1 and r=d−at satisfies |r|≤a/2. Put G=3^max(r,0) Xᵗ−3^max(−r,0). We have G(x)=3^max(−r,0)(3ᵈ−1), so N divides G(x).

Write the primitive nonconstant irreducible integer factors of F as H. Each H(x) divides F(x), including when F has nontrivial content. If H and G have no common root, the integer Res(H,G) is a polynomial combination of H and G with integer coefficients. Hence |H(x)| divides |Res(H,G)|. For D=deg H, write M(H)=|lc H|∏max(1,|β|) over all roots with multiplicity. The bound M(H)≤M(F)≤‖F‖₁≤L follows from multiplicativity, M≥1 on nonzero integer polynomials, and the unit-circle integral formula for Mahler measure. Thus

    (x/2)^D ≤ |H(x)| ≤ |Res(H,G)| ≤ 2ᴰ 3^(D|r|) M(H)^t.

The upper bound follows directly by evaluating G at every root of H and multiplying by |lc H|ᵗ. Taking logarithms gives t log L ≥ D(a log 3/2−2 log 2). For a positive bracket, use D≥1 and d≥a(t−1/2). When the bracket is nonpositive the asserted inequality is automatic.

## The common-root exception

Suppose every H has a common root with G. Irreducibility over the rationals gives H|G there, so every root of F has modulus R=3^(−r/t). For each fourth root w of −1, the roots of P(X)−w all have this modulus. The product of their moduli gives |P(0)−w|=|lc P|Rᵐ, independent of w. The four w have both positive and negative real part and P(0) is real, so P(0)=0.

Consider the monic normalization Q of P(RZ)−w. All its roots lie on the unit circle. Replacing every root by its reciprocal conjugate preserves the multiset. Consequently the coefficients satisfy qⱼ=q₀ conjugate(qₘ₋ⱼ). For 0<j<m both intermediate coefficients are independent of w, whereas q₀=−w/(lc(P)Rᵐ) changes with w. Comparing any two distinct w shows that all intermediate coefficients vanish. Thus P=cXᵐ. The relation |c|Rᵐ=1 gives |c|ᵗ=3^(mr), so c=±3ʰ with h≥0. For b=h+ma>0 one has 3^(4b)≡−1 modulo 3^(4b)+1. Its order divides 8b. Every proper divisor of 8b is ≤4b and 3ᵉ−1<3^(4b)+1 for all such e. This proves the exact exceptional formula.

## Finitely many small orders for all fixed smooth supports

Fix any finite set S of rational primes. As positive S-smooth integers u tend to infinity through values for which |P(u)| is not a power of 3,

    ord_(P(u)⁴+1)(3) / log u → ∞.

For a proof, suppose there are infinitely many exceptions d≤C log u. Use the two coprime polynomials F(X,Y)=P(X)⁴+1 and G(X,Y)=Y−1 at (u,3ᵈ). They do not both vanish at the origin. Their positive integer gcd is exactly P(u)⁴+1, whose logarithm is 4m log u+O(1). Both coordinates lie in the multiplicative group of S∪{3}-units. The Corvaja–Zannier gcd theorem applied with sufficiently small positive ε shows that, with finitely many exceptions, these points lie in finitely many translates of proper algebraic subgroups of the two-dimensional torus. This uses the total logarithmic gcd; the nonvanishing hypothesis at the origin is essential in this application.

An infinite translate gives a relation uᴬ3^(Bd)=λ with integers A,B not both zero. If A=0, d is constant and P(u)⁴+1 divides a fixed integer. If B=0, u is constant. Both contradict unbounded u. Otherwise taking valuations at all primes away from 3 fixes those of u. Thus u=v3ᵃ for a fixed positive integer v coprime to 3 and unbounded a. Apply the preceding effective theorem to P(vX). If it is exceptional, every |P(u)| on the translate is a power of 3. Otherwise d grows at least quadratically in a, whereas log u is linear. Both alternatives contradict the choice of the infinite sequence.

References: Corvaja and Zannier, *A lower bound for the height of a rational function at S-unit points*, https://arxiv.org/abs/math/0311030. For the exact total gcd formulation see Aaron Levin and Julie Tzu-Yueh Wang, *Greatest common divisors of analytic functions and Nevanlinna theory on algebraic tori*, Theorem 1.13(2), https://doi.org/10.1515/crelle-2019-0033.

## Relation to MSE3336724

For k=|P(u)| the original congruence requires d to divide k⁴. Along the smooth input sets above any hypothetical solution with |P(u)| not a power of 3 must eventually have d larger than every fixed multiple of log u. For the pure-power exception k=3ᵇ, b>0, its exact even order rules out divisibility. Superlogarithmic growth alone leaves the full congruence open. This paper is independent of the finite ECPP certificates used for the 5ℓᵃ classification.
