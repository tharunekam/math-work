# Finiteness of comparable two-spike triangular outputs

Let D be ordinary decimal adjacent absolute difference and T(n)=n(n+1)/2. For any fixed real K>1, there are only finitely many exponent pairs (r,s) with 0<r<s≤Kr for which

    D(T(n)) = T(2(10^r+10^s))

has a solution n. For each such pair the set of n is also finite. There are also finitely many solutions with any fixed lower exponent r≥0. Thus along any infinite sequence of distinct exponent pairs the lower exponent r and the ratio s/r both tend to infinity (the possible r=0 terms are finite). The bound is ineffective. The result treats two independently varying exponents and does not cover arbitrary triangular outputs.

First assume s/r stays in a compact subinterval of (1,∞). The [two-spike confinement theorem](https://github.com/tharunekam/math-work/blob/cf9314e3c4801f58df530e97f6dcdee83dd58870/research/math-fleet/workers/w109/runs/a087597/independent/TWO_SPIKE_SLOPES.md) puts all exponent pairs on finitely many rational affine lines. A line containing infinitely many of them admits a parametrization r=ik+r₀, s=jk+s₀ with positive coprime integers i<j and k unbounded above. Translating k allows r₀,s₀≥0.

[W53's fixed-output theorem](https://github.com/tharunekam/math-work/blob/e707a3b88ac51052a0e0d687261167b80a5f4feb/research/math-fleet/workers/w53/runs/20261204T2236Z-a087597/inversion/DECIMAL_INVERSE_RIGIDITY.md) applies because 2(10^r+10^s)²+10^r+10^s is integral polynomial in X=10^k. Infinitely many solutions give a rational polynomial P of degree h, an integer b, leading digit a∈{1,…,9}, terminal digit u∈{0,…,9} and a fixed pattern of signs such that the input length is 2hk+b and

    P² = B + 8a·10^b X^(2h),
    B = b₀ + 80(±x ±y ±2x² ±4xy ±2y²),
    x=10^r₀ X^i,     y=10^s₀ X^j,     b₀=9−8u.

In particular h≥j and p₀=P(0)∈{±1,±3}. The output positions r,s,2r,r+s,2s are distinct at all large k unless s=2r identically. In the latter case the digits 1 and 2 combine to digit 3 and both contributions receive its actual sign. If j=2i but s≠2r, two distinct signed digits occupy the same polynomial degree with their own decimal offsets. The displayed formula includes all these cases. At h=j the top output digit at position 2s gives b≥2s₀+2.

## An initial square in characteristic five

Write λ₁=(2r₀+1)/(2i) and λ₂=(2s₀+1)/(2j), and first assume they differ. Let λ be the smaller. Among the five displayed terms of B, the minimum of the 5-adic valuation divided by its polynomial degree is λ, uniquely at the quadratic packet of degree e=2i or 2j with the smaller ratio. Indeed the other quadratic packet has the larger ratio. The cross term's ratio is the weighted average of the two ratios, with weights i and j. The linear packets have strictly larger ratios than their respective quadratics. For j=2i, summing terms of the same degree preserves the unique minimum.

Pass to a finite extension of the 5-adic numbers containing an element γ of valuation λ, with v(5)=1. Substitute X=Z/γ and reduce integral coefficients modulo the maximal ideal. All nonconstant packets other than the packet of degree e vanish. The constant survives. Also P(Z/γ) is integral: up to degree h the head never enters, and in the coefficient recurrence one divides by 2p₀, a 5-adic unit. Hence its square and the head term are integral. The residue square is a binomial with constant and term at e, or a trinomial with additional term at 2h. If h=j, then v₅(8a10^b)≥2s₀+2 > λ·2j and the head vanishes on reduction. If h>j the three possible degrees are distinct.

Over any field of characteristic five, a binomial with nonzero constant and positive degree cannot be a square. Over the algebraic closure, remove any common 5th powers: the remaining nonzero roots are simple, and multiplying their multiplicity by a power of five keeps it odd. A square trinomial 1+cZ^e+dZ^n with 0<e<n and nonzero c,d must satisfy n=2e. Again remove common 5th powers from the exponents, preserving squarehood. If five divides just one of e,n, the derivative is a monomial and has no common root with the trinomial. If five divides n−e but neither exponent, Z times the derivative is e times the trinomial minus e, giving the same conclusion. Otherwise the nonzero roots of the derivative are simple, so every root of a square trinomial must have multiplicity exactly two. Its n/2 distinct roots all solve a nonzero binomial equation of degree n−e from the derivative, and one of degree e by subtracting Z times the derivative from n times the trinomial. Thus n/2≤min(e,n−e), which forces n=2e.

Therefore h=j is impossible, and h>j must satisfy h=e. If e=2j, all coefficients of P² at degrees h+1 through 2h−1 vanish; descending through them gives P=p₀+p_h X^h, inconsistent with the nonzero packet at degree i<h. If e=2i, then j<h=2i. Write P=p_h X^h+R. Its square minus p_h² X^(2h) has degree h+deg R, which must be 2j because the coefficient of the isolated highest packet is nonzero. Thus deg R=2j−h<j. But the first possible positive degree of P is i and j<2i. Comparing at j gives p_j=B_j/(2p₀)≠0. This contradiction excludes every line with unequal ratios.

## The centered exceptional lines

It remains to treat j(2r+1)=i(2s+1). Coprimality gives 2r+1=i(2k+1) and 2s+1=j(2k+1) for some integer k, with i,j both odd. Apply the same W53 theorem using this k, r₀=(i−1)/2 and s₀=(j−1)/2. Change variable to Z=√10 X so x=Z^i/√10 and y=Z^j/√10. In this variable B is

    b₀ + 8√10(±Z^i ± Z^j) + 16(±Z^(2i) ±2Z^(i+j) ±Z^(2j)).

The head coefficient becomes 8a10^(b−h). Decompose the rescaled P into its even and odd parts E,O in Z. Since the original P was rational, E has rational coefficients and O/√10 has rational coefficients. Only the two linear packets have odd degree, so

    2EO = 8√10(±Z^i ± Z^j).

Consequently E=p₀A and O=(±4√10/p₀) Z^i C where A,C∈ℚ[Z], each has constant 1 and AC=1±Z^(j−i). Each root of these factors is a root of unity, and each rational constant-one factor is a product of constant-one normalizations of cyclotomic polynomials. Their leading coefficients therefore both belong to {−1,1}. Since E has only even degrees and O only odd ones, the squared leading coefficient of P is p₀² if E dominates and 160/p₀² if O dominates.

If h>j, this squared leading coefficient equals 8a10^(b−h). The integer p₀² is 1 or 9. Neither equals 8a10^t with 1≤a≤9 and t integral: for t≥0 the multiple of 8 is impossible, and for t<0 the equation 8a=p₀²10^(−t) would need −t≥3 by 2-adic valuation but 8a≤72. In the other case 8a10^(b−h)=160/p₀². The choice p₀²=9 is excluded by its denominator at three. The choice p₀²=1 forces a=2 and b−h=1. In this case b₀=1 means u=1. Across consecutive input digits the parity of each signed difference equals the parity of its absolute value, so the leading digit a and the terminal digit u have the same parity: the output's digit sum is 1+1+2+4+2=10. This contradicts a=2.

If h=j then h is odd, so O dominates. The top-packet identity is

    160/p₀² = ±16 + 8a10^(b−j).

Here b−j≥1 by the input length bound. For p₀²=9 the left side fails integrality. For p₀²=1, after division by 8 the equation would require a multiple of ten to be 18 or 22. This exhausts the centered lines and proves finiteness when the ratios stay inside a compact subinterval of (1,∞).

## The boundary slope one and each fixed lower spike

The confinement proof extends to 1<s/r≤K. In its two Subspace Theorem arguments the size estimates need only r≤s≤Kr. The only use of a limiting slope strictly greater than one was in the Laurent-square specialization on a plane cL=αr+βs+d, c>0. At a limiting slope θ=1, the exact length inequality is

    αr+(β−2c)s+d≥2c.

If α+β−2c>0, a rational specialization j/i>1 remains available. If α+β−2c=0 and β−2c>0, all sufficiently close slopes to the right give the required strict inequality. If both α and β−2c vanish, the existing equal-head argument applies. If α+β−2c=0 and β−2c<0, the displayed inequality bounds s−r from above, placing these integer pairs on finitely many diagonal affine lines. A negative value at θ=1 is impossible along an unbounded sequence with that limit. Thus only diagonal lines are new. Each has a fixed gap g=s−r>0. Put X=10^r. The output becomes 2(1+10^g)²X²+(1+10^g)X. Its degree-one signed packet coefficient is 80(±1±10^g)≠0, and its degree-two coefficient 80(±2±4·10^g±2·10^(2g)) has 5-adic valuation one. W53 gives h=1 or 2. If h=1, the head offset b≥2 by length, so the top square coefficient has 5-adic valuation one. If h=2, the vanishing degree-three coefficient forces p₁=0, contradicting the nonzero degree-one packet.

More generally, let Q(X)=q₂X²+q₁X+q₀ have nonnegative integer coefficients, q₁>0 and 5∤q₂. There are only finitely many triangular m with D(m)=Q(10^k) for some k. The degree-one signed packet is nonzero because its highest nonzero digit dominates the sum of every possible lower digit. The degree-two signed packet is 80 times a signed digit sum whose units digit is nonzero modulo 5; hence it has 5-adic valuation one. These are exactly the two properties used in the preceding degree-one and degree-two contradictions. This argument allows a nonzero q₀. Taking Q(X)=T(2(c+X)) for any integer c≥1 gives q₂=2 and q₁=4c+1. In particular each fixed lower spike c=10^r gives only finitely many pairs. W53's growth bound gives finitely many triangular preimages of each fixed output, proving the assertion about n as well.
