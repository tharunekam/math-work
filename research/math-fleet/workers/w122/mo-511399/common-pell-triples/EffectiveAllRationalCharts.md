# An effective decision for every marked chart in a rational isogeny class

Fix a rational elliptic curve E with a certified Mordell–Weil basis and torsion subgroup. For any finite list of rational isogenies from E, one can compute **every** positive integer quadruple (a,b,c,x), with a<b<c, such that the smooth projective model of y²=(1+ax)(1+bx)(1+cx) is isomorphic to a target of one of these isogenies over the rationals and the value at x is a square. In particular one can decide the six-input question on the entire rational isogeny class once an exhaustive isogeny list is supplied. Only one curve in the class needs a certified basis. No cutoff on the abscissas or coefficients is an input to this decision.

The algorithm may give a very large finite bound. The completed calculations on class 21840f and on the twenty rank-three split curves reduce the initial bound by lattice reduction. The general termination proof below also covers all higher ranks. [Class 21840f](AllOrigins21840f.md) · [Rank-three classifications](AllOriginsRankThree.md)

## Reducing an arbitrary chart to a large real coordinate

Write F for the isogeny target. Three rational finite roots force full rational two-torsion. Choose a monic model of F given by Y²=f(Z)=Z(Z−p)(Z−q), with integers 0<p<q. Complete the square in the ordinate, translate the least rational root to zero, and scale the abscissa and ordinate by a square and a cube to clear denominators. On a chart from the given cubic, a pointed isomorphism makes the map on abscissas affine. A translation of the target by a rational point makes any genus-one isomorphism pointed. The positive leading coefficients force this affine map to increase. Thus the original abscissas 0 and x>0 correspond to u and Z with Z>u>q.

The three integers k=Z/u, j=(Z−p)/(u−p), l=(Z−q)/(u−q) satisfy 2≤k<j<l. For Z=N/D reduced, the common-origin inequality gives q(q−p)D²<pN and Z>2q. Because q(q−p)/p>1 we obtain h(Z)=log N<2 log Z. These are necessary conditions even when u varies over all rational origins and the slopes have arbitrary common factors. [Denominator proof](../projective-grids/FixedIsogenyClass.md)

## Bounding the whole rational group

Let φ:E→F have degree d. The dual isogeny gives [d]Q=φ(φ̂(Q)) for every Q in F(ℚ). Consequently
     
    [d]Q = m₁H₁ + ⋯ + mᵣHᵣ + T,

where Hᵢ=φ(Gᵢ) are images of the supplied free generators and T is in the image of E(ℚ) torsion. These Hᵢ are independent. Let M=max |mᵢ|. The rank-zero case only requires the finite rational preimages under [d] of the torsion images. In positive rank fix a rational lower bound λ>0 for the least eigenvalue of the canonical height Gram matrix of the Hᵢ. A computable C on the chosen coordinate satisfies ĥ(Q)≤h(Z(Q))/2+C. Therefore

    λM²/d² ≤ ĥ(Q) < log Z(Q) + C.

Both constants can be certified by interval arithmetic. On the abscissa, duplication is a rational map given by two homogeneous quartics with nonzero resultant. Coefficient and resultant bounds give an explicit bound for the absolute difference h(Z(2Q))−4h(Z(Q)). Telescoping furnishes certified heights of the generators and their pairwise sums to arbitrary precision. The positive definiteness of the true matrix guarantees termination of rational interval tests for a positive λ. The numerical implementation on 21840f shows these steps in detail. [Height calculations](AllOrigins21840f.md)

Let Ω be the real period in the differential convention dZ/Y, and take the real elliptic logarithm u(Q) on the identity component. All points with Z>2q lie on that component. Up to sign its absolute value is the integral from Z to infinity of 1/√f(v), bounded by 2/√(Z−q)<2√(2/Z). Take an even positive multiple L of the torsion exponent on E. Each LHᵢ lies on the real identity component. Choose logarithms uᵢ of these rational points of absolute value at most Ω/2. For some integer n,

    Ld u(Q) = nΩ + Σ mᵢuᵢ,       |n| ≤ (Ld + rM)/2.

For a nontorsion Q the form is nonzero. All periods, generator heights and logarithms are effective constants on the fixed curve, and the nonzero linear form uses the real period and logarithms at r rational points. The explicit David bound gives a computable K such that

    −log |Ld u(Q)| ≤ K (1 + log(2+M))^(r+3).

Indeed, choose the parameters Aᵢ to exceed the canonical heights, coefficient height and the period-area terms in the appendix theorem of Stroeker and Tzanakis. Take their parameter ℰ=e and t=1. An integer B bounded by C₁(2+M), with effective C₁, dominates exp(Aᵢ), Ld+rM and 16. Bounding both logarithmic factors of the theorem by computable multiples of 1+log(2+M) gives the displayed exponent. The constants incorporate the fixed change to short Weierstrass coordinates and the differential convention. [Explicit linear-form theorem, appendix](https://www.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf)

The upper real integral bound and the canonical height inequality now imply, with a computable K′>0 and s=r+3,

    M² ≤ K′ (1+log(2+M))^s.

For M≥1 use log M ≤ s M^(1/s) and log(2+M)≤log 3+log M. This yields the explicit finite bound M ≤ K′(s+3)^s. Enumerate every integer vector in that box and every torsion image T. For each resulting right hand side R compute the rational fiber [d]⁻¹(R), for example by factoring the rational abscissa equation for multiplication and checking all rational ordinates. The fiber over infinity is handled by the division polynomial and the identity point. Each fiber is finite. This also includes every torsion Q, which necessarily has M=0. Applying the two initial inequalities leaves the complete candidate list.

## Reconstructing and certifying every coefficient triple

At a candidate Z=N/D, put E₀=N−pDk. Integrality of j implies E₀ divides k(N−pD). Multiplication by pD shows E₀ divides N(N−pD). Enumerate the positive divisors E₀ of this integer and recover k=(N−E₀)/(pD). Keep exactly those with k≥2 integral, qDk<N, both remaining ratios integral and kjl a perfect square. Set g=gcd(k−1,j−1,l−1). The primitive slopes are ((k−1)/g,(j−1)/g,(l−1)/g) at input g.

These tests suffice for class membership as well as for the original square. The point above Z supplies f(Z) a rational square, and f(Z)/f(u)=kjl is a square. Thus f(u) is a nonzero rational square. Substituting Z'=u+((Z−u)/g)x' and dividing Y by a rational square root of f(u) gives exactly the reconstructed positive cubic. Multiplying the primitive slopes by any positive divisor of g and dividing the input by that divisor supplies all nonprimitive quadruples. Deduplicating and grouping by coefficient triple gives every positive mark belonging to that triple. [Independent divisor verification](origin-divisor-audit/README.md)

This is an effective theorem given the stated group and isogeny data. It neither requires a general algorithm to certify the Mordell–Weil rank of an arbitrary input curve nor supplies one. The global six-input existence problem ranges over infinitely many isogeny classes.
