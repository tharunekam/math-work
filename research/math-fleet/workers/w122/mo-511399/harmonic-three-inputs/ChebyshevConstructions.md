# Four positive marks from a harmonic progression and the cubic Chebyshev polynomial

Choose n≥3 and a positive divisor a of all three integers n(n−2), n²−4, n(n+2). Write K=n(n²−4)/a and T=n+Kb. Set

    c=K²b³+3nKb²+(3n²−3)b+a.

For every positive b satisfying T²−(n²−3)z²=3 in integers, the following are four square inputs of (1+ax)(1+bx)(1+cx), provided they are distinct.

    u=n(n−2)/a,   v=(n²−4)/a,   w=n(n+2)/a,
    h=(T²+nT+n²−4)/a.

Admissible a divides 1, 4 or 8. To see this, any common divisor divides 4n and n²−4, and its odd prime divisors would divide both n and 4. When n is odd, a=1. When n is divisible by four, n²−4 has 2-adic valuation two. When n is twice an odd integer, the minimum of the valuations of n(n−2) and n(n+2) is three. In each case a divides K and 8, so h is integral. Its size eventually exceeds all three fixed heights.

The four ordinates, in the displayed order, are

    (n−1)(1+bu)(T−1),     (n²−3)z(1+bv),
    (n+1)(1+bw)(T+1),     (1+ah)(1+bh).

Indeed n+Kc=T³−3T, the polynomial obtained from the cubic Chebyshev polynomial by doubling its argument coordinate. The identities

    T³−3T+2=(T+2)(T−1)²,
    T³−3T−2=(T−2)(T+1)²

give 1+cu=(1+bu)(T−1)² and 1+cw=(1+bw)(T+1)². At v one has 1+cv=(1+bv)(T²−3). Finally c=a+b+abh gives 1+ch=(1+ah)(1+bh). The endpoint constants 1+au and 1+aw are the squares (n−1)² and (n+1)² respectively.

For each n, D=n²−3 lies strictly between (n−1)² and n². Begin with the norm-three element n+√D. Take a positive integral norm-one Pell unit, then a positive power of it congruent to 1 in the finite ring (Z/KZ)[√D]. Multiplying the seed by successive powers gives arbitrarily large T≡n modulo K, so b=(T−n)/K is positive and integral. Consequently each n gives infinitely many coefficient triples with four distinct positive inputs. This construction gives no six-mark witness by itself.

In the example n=4, a=4 the coefficients are (4,b,144b³+144b²+45b+4), the fixed heights are 2,3,6, and the moving height is 36b²+36b+11. The scalar Pell condition is (12b+4)²−13z²=3. The recurrence (b,z)↦(649b+195z+216,2160b+649z+720) preserves it and strictly increases b. Starting at (21,71) gives a curve with coefficients (4,21,1398037) and marks 2,3,6,16643. Starting from the degenerate seed (0,1) gives b=411 as the next member.

The general square-product problem and Sadowski's earlier four- and five-mark constructions are documented by Dujella. This construction uses the fixed reciprocal heights in arithmetic progression and the displayed cubic identities. https://mathoverflow.net/questions/511399

ChebyshevMarks.lean states the integer four-mark certificate, coefficient and input inequalities, and a strictly increasing Pell sequence for the example n=a=4. An independent exact continued-fraction scan of the norm-three equation verified its four designated ordinates throughout the wider family. The current branch records the checker result separately.
