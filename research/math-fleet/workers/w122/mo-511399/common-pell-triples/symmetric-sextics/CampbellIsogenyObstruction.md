# The split two-torsion condition in Campbell's arithmetic-progression construction

No rational specialization of Garikai Campbell's six-term cubic pencil, and no quadratic twist of one, belongs to a rational isogeny class containing an elliptic curve with full rational two-torsion. This also covers Campbell's seven- and eight-term cubic subfamilies. His separate numerical twelve-term quartic has the same obstruction. Curves defined by three distinct nonzero linear factors over the rationals have full rational two-torsion, so this rules out transferring these particular arithmetic progressions to such a curve.

## The cubic pencil

Put z=2x−5 and τ=2t−5 in Campbell's construction. Let W=(z²−1)(z²−9)(z²−25), P=z³−35z/2. Up to a rational square scaling of the ordinate, the equation is

    9Fτ(z) = [8(z−τ)P−189]²−64(z−τ)²W
    Fτ(z) = −336τ z³+(336τ²+7480)z²−9080τ z+1600τ²+3969.

This follows either by expansion or by applying the monic square-root-polynomial-part construction to (z−τ)²W. Campbell excludes τ=0, the degenerate degree-two case.

If Fτ(z)=0 with z rational, then z≠τ and W must be a rational square. Writing W=w² gives a point with coordinates X=(z²−1)/4, Y=w/8 on

    E: Y²=X(X−2)(X−6).

Its rational group consists of the three finite two-torsion points and infinity. Indeed, the standard two-isogeny descent map on y²=x(x²+Ax+B) has image represented by the signed squarefree divisors of B. On E the image is exactly {1,2,3,6} by real positivity and the rational two-torsion. The dual curve has coefficients 16 and 16. For a possible dual class b in {−1,2,−2}, a primitive solution would have

    n²=b u⁴+16u²v²+(16/b)v⁴.

For b=±2, reduction modulo 16 excludes both parities of u. For b=−1, it forces u even and v odd. Dividing by 16 gives (n/4)²=−(u/2)⁴+u²v²−v⁴, which is 2 or 3 modulo 4. Thus the dual image is trivial, and the two-isogeny rank formula gives rank zero. Good reductions at 5 and 7 have 8 and 4 points, respectively, which bound the rational torsion by four (using the other prime for each primary component). The minimal model obtained by translating X by three is Cremona 192b2, with the same full group in Cremona's data and LMFDB.

Consequently z is one of ±1, ±3, ±5. At the three positive roots, the square values of Fτ are (44τ−107)², (68τ−267)², (100τ−437)². Reflection changes both signs of z and τ. These six distinct τ give precisely the six parameters with a rational cubic root, each with exactly one.

At such a root r put L=−336τ. In monic coordinates X=L(z−r), Y=L y, the curve is Y²=X(X²+AX+B), where B=LF′τ(r). The square identity gives B squareclass 336τ W′(r). For r=1 the prime 107 has odd valuation, for r=3 this number is negative, and for r=5 the prime 19 has odd valuation. Reflection gives the same results for negative r. Thus B is never square. The quotient by the sole rational kernel has equation with quadratic factor X²−2AX+(A²−4B) and discriminant 16B, so the quotient also has only one rational subgroup of order two. Its only rational two-isogeny returns to the original vertex.

A rational cyclic isogeny factors into rational prime-degree isogenies. Any other rational isogeny differs from one with cyclic kernel by multiplication maps. Odd-degree isogenies induce isomorphisms of the full two-adic Tate modules and commute with quotient by the corresponding rational subgroup. Hence they preserve both the rational two-torsion and its possible enlargement through a subsequent two-isogeny. A curve with no rational point of order two cannot start a nontrivial cyclic two-isogeny chain. At the exceptional parameters the chain only alternates between the two nonsplit vertices up to odd-degree isogeny. Quadratic twists preserve every splitting check above because they multiply B and the discriminant of the quadratic factor by rational squares.

## The separate twelve-term quartic

Campbell's explicit degree-four equation v(x) in Theorem 3.1 becomes

    16 v((z+11)/2)=429z⁴−14274z²+94501.

The map (z,y)↦(429z²,429zy) from this even quartic to the curve Y²=X(X²−14274X+40540929) has degree two. Both curves have rational origins, so it yields a rational isogeny after translating the image origin. Here B=40540929=3·11⁴·13·71 and A²−4B=41583360=2⁸·3·5·7²·13·17. Both are nonsquares, and the same two-vertex argument proves the assertion for this quartic and its quadratic twists.

## Sources

Garikai Campbell, *A Note on Arithmetic Progressions on Elliptic Curves*, Journal of Integer Sequences 6 (2003), Theorems 2.3, 2.5, 3.1. https://cs.uwaterloo.ca/journals/JIS/VOL6/Campbell/campbell4.html

Cremona 192b2 (LMFDB label 192.c2), minimal model [0,1,0,−9,−9], rank 0 and rational torsion of order 4. https://www.lmfdb.org/EllipticCurve/Q/192b2/
