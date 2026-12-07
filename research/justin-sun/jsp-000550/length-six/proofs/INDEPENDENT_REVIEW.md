# Independent six-term terminal check and elliptic-chart audit

For positive six-term blocks let u=2n+7, v=2m+7 with 7≤u<v odd and n,m≥0. Over all four possible unequal normalized product ratios, the only positive doubled-center pairs are (17,19),(33,37) at ratio 2 and (13,15) at ratio 5/2. All three give equal LCMs and overlapping intervals. The common LCMs are 27720, 1627920 and 2520 in that order. The other two ratios, 5 and 10, give no positive pairs. This independent terminal enumeration uses the certified bound u<10^37. It does not assume the computed list of points in the separate terminal verifier.

## Continued-fraction determinant enumeration

Write H(u)=(u²−1)(u²−9)(u²−25). Since H(u)/u⁶ is strictly increasing for u≥7, any solution aH(v)=bH(u) satisfies 1<t=v/u<β=(b/a)^(1/6)<3/2. Divide by au⁶ and use H(u)=u⁶−35u⁴+259u²−225. As tʲ<β⁶=b/a≤10 for j=2,4, the resulting inequality is

    |t⁶−β⁶| < (350+2590/49+2250/49²)/u² < 420/u².

The derivative of t⁶ on [1,β] is at least 6, so |β−t|<70/u². Put N=2^512 and take A=floor(Nβ) using only the integer sixth root inequality aA⁶≤bN⁶<a(A+1)⁶. For the reduced positive p/q=v/u one has |A/N−p/q|<71/q² because q≤u<10^37 and q²<N.

Expand the rational A/N by the Euclidean algorithm. For adjacent convergents p_j/q_j,p_(j+1)/q_(j+1) take the entire band q_j≤q<q_(j+1), cutting at 10^37. Their determinant has absolute value one; also |q_j A/N−p_j|≤1/q_(j+1), which is checked explicitly for every band using integer arithmetic. It follows that h=pq_j−q p_j is an integer with |h|≤72, because

    |h| ≤ q_j|p−qA/N|+q|q_jA/N−p_j| < 71q_j/q+q/q_(j+1) ≤72.

For each signed h, solve q p_j≡−h mod q_j and visit all q in this one residue class in the band. Then p=(q p_j+h)/q_j. This parametrizes every possible reduced direction without using the separate Farey traversal. Primitivity, odd coordinates, order and the original rational-approximant proximity are all checked.

For each direction write u=gq,v=gp. Every term of aH(gp)−bH(gq) has factor g² except its constant 225(b−a). Thus g² divides 225(b−a). The finite loop tests every positive odd g with that property and 7≤gq≤10^37, then evaluates both products exactly. Across all four ratios the driver visits 285130 determinant pairs and checks 42695 candidate positive products after the norm and divisibility filters. It recomputes both actual block LCMs for every solution. Run python3 enumerate.py and compare with solutions.json.

## Domain and signed infinity

The original endpoint n can be zero without introducing a zero term, since the block starts at n+1. The product reduction uses X=u²,Y=v² and G(T)=(T−1)(T−9)(T−25), so every genuine pair has X≥49, Y>X. The graph parametrization takes s=X−1 and w=Y−1, both strictly positive, and l=w/s>1. In the nonsingular integral Weierstrass model the forward map has unscaled coordinates

    U=(4rw²−2r²s²−48rw+48r²s+3rws)/w²,
    V=((U²−4r²)w−(3rU+6r³)s)/(2rs),

rescaled to (a²U,a³V), r=b/a. Only r,s,w occur as variable denominators and all are positive here. direct_map.py checks the Weierstrass identity in this chart independently by substituting r=w(w−8)(w−24)/[s(s−8)(s−24)]. The substituted denominator cannot vanish since s≥48. The only poles of the generic inverse additionally requiring U²−4r²≠0 have no bearing on this total forward map. Points at l=0, l=∞, s=0 and the zero-product grid are all outside the positive domain. The signed candidate is a rational point because the forward expression is rational at all such centers.

For a direct check of the differential, implicitly differentiate w(w−8)(w−24)=r s(s−8)(s−24) and verify

    (3w²−64w+192) U_s+r(3s²−64s+192) U_w=16V.

This gives the integral-model invariant differential 8dX/(aG′(Y)). Its equality initially on a dense open set extends over any removable presentation zeros because both sides are regular along the exterior branch. Here G′(Y)>0 already for Y≥49, and G′(Y)>2Y² for Y≥100.

To test the sign at infinity independently let T=1/s. The exterior slope solves l³−r−32(l²−r)T+192(l−r)T²=0, and at T=0 its unique real solution γ=r^(1/3) has nonzero derivative 3γ² with respect to l. The implicit branch has l′(0)=32(γ²−r)/(3γ²). Thus its quartic ordinate h=((l³−r)/T−16(l²−r))/8 tends to 2(γ²−r)<0. Its unscaled U coordinate tends to 4r−2rγ+3γ². The other ordinate at l=γ belongs to a finite point with X=1+6(γ+1)/γ<13. It cannot be the limit of the exterior positive branch. Likewise l=r with finite s≠0 implies X=1+32/(r+1)<13. The forward slope dominates all exceptional affine denominators. The other two geometric infinity points are nonreal and cannot occur along the real arc. The positive integrand from finite X toward infinity makes its reversal sign negative. Consequently the short log from the specified Pγ to the moving point satisfies −4/(aX)≤v<0 for X≥100. The small range 49≤X<100 is inside the final numerical cutoff without use of this inequality.

Doubled logarithms are necessary to use the exact primitive period with the recorded choices of representatives. The coefficient of 2Pγ is −1, so the integer vector is always nonzero and the map used in Gaudron's tangent quotient is split integrally. The archimedean residual is 8/X, where X=u². After the two exact lattices one obtains X<10^73 and then u<10^37. The pole-trace reduction excludes all rational translates by geometric torsion, which is stronger than merely asserting Pγ is not rational. Endpoint heights are for 2[O] and the Gram normalization is the x-coordinate height, as required. Run python3 direct_map.py and compare with direct_map.json for the direct algebra and the images of all three positive solutions. The earlier height, Gaudron and sign certificates are bound by ../length6-arch/LENGTH6_SHA256SUMS.
