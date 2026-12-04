# An all-index exclusion for the half of a maximal-height pivot

Normalize a positive additive cube grid at its smallest root 1. A normalized axis root r>1 on a positive gap D=r³−1 gives the point R=(r,−1) on the Fermat cubic X³+Y³=D. A graph neighbor s>1 gives P=(z,−s) with z³=r³+s³−1. If H(r)≥H(s), then R cannot equal either 2P or −2P on this elliptic curve. No rank assumption is needed.

Normalize P by dividing its two coordinates by s. It now has coordinates (v,−1) with v=z/s>1 on X³+Y³=v³−1. The original pivot, under the same rescaling, still has positive upper and lower roots and upper/lower ratio r. Negation exchanges the two Fermat coordinates. On a Fermat cubic with rational origin [1:−1:0], the tangent construction gives

    2(v,−1) = ( (2v³−1)/(1+v³),  −v(2−v³)/(1+v³) ).

For an elementary check, the tangent has slope −v². The third collinear point is the inverse of the double, and substitution into the cubic gives the displayed pair. The first coordinate of 2P is strictly positive when v>1. Consequently −2P, whose second coordinate is that positive number, cannot be the rescaled R. For 2P to have negative second coordinate, one needs v³<2. Furthermore the rescaled R has lower root exactly 1/s, so its ratio and the neighbor are

    r = (2v³−1)/(v(2−v³)),
    s = (1+v³)/(v(2−v³)).

Write v=A/B in lowest positive terms. The two corresponding numerators over their common positive denominator A(2B³−A³) are B(2A³−B³) and B(A³+B³). Each numerator is coprime to A, and B is coprime to 2B³−A³. Thus the two cancellation factors are gcd(2A³−B³,2B³−A³) and gcd(A³+B³,2B³−A³). Each divides three: the first divides 3A³ and 3B³ by taking integral linear combinations, and the second divides 3B³ as well as A³+B³, which is coprime to B. Both equal three precisely when 3 divides A+B, as follows by reducing modulo three. Otherwise both equal one.

Since both r,s exceed one, their projective heights are their reduced positive numerators. The numerator for s exceeds that for r by B(2B³−A³)>0, and the identical gcds preserve this ordering. Therefore H(s)>H(r), contrary to the chosen direction. In a common cyclic group with R=kG and P=nG this excludes |k|=2|n|. The statement outside the cyclic case is exactly R≠±2P.

The converse directional observation also holds at any normalized pivot: P=±2R cannot have a positive lower root greater than one, since its possible lower roots are r(2−r³)/(1+r³)<1 and −(2r³−1)/(1+r³)<0. Only the half-index assertion needs maximality of height.
