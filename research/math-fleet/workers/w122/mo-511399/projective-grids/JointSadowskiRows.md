# All polynomial replacements in four square classes at two moving inputs

Let t be an indeterminate, v=4t+1, b=12t+7 and c=(t+1)b+1. The signature of d∈ℚ[t] is the pair of rational-function square classes of 1+td and 1+vd. The four distinct signatures of 0,1,b,c form a group of order four. The exact list below describes every polynomial d in all four signatures. The formulas specialize to integer coefficients for every positive integer t.

* For the signature of 1 the only polynomial is 1.
* For the signature of b, take odd k≥1 and let X+Y√(v²−1)=(v+√(v²−1))^k. Then d=((3t+1)X²/v−1)/t.
* For the signature of c, take k≡3 mod 6, k≥3. Write (√(t+1)+√t)^k=P√(t+1)+Q√t. Then d=((3t+1)(t+1)P²/v−1)/t.
* For the signature of 0, start at (U,V)=(1,1) or (1,−1). Repeatedly apply (U,V)↦((8t+1)U+4tV,4vU+(8t+1)V). The resulting d=(U²−1)/t include zero. Both signs of the seed and nonnegative numbers of steps suffice.

Any three distinct coefficients with signature product trivial preserve the positive inputs t and v. The four classes are a subgroup because the product of the three original factor values is square at both inputs. They are distinct over ℚ(t), for example by the simple factors t+1,3t+1 and 4t+1 in their first coordinates. These assertions concern all polynomial degrees within the four specified classes.

## The two Pell equations

If a squarefree polynomial times a rational-function square is polynomial, the rational function has no finite pole. For the b class write 1+td=(3t+1)vU² and 1+vd=8(3t+1)(2t+1)V². Both U and V are polynomials. Subtracting t times the second equation from v times the first gives (vU)²−(v²−1)V²=1. In the Laurent coordinate w=v+√(v²−1), v=(w+w⁻¹)/2. The element vU+√(v²−1)V and its reciprocal are Laurent polynomials, hence it is ±w^k. Its real part is divisible by v precisely for odd k, by evaluation at w=i. The displayed expression for d is polynomial. Indeed X is divisible by v and its value at t=0 is 1 in absolute value. The integer Chebyshev recurrences preserve integrality after these two exact polynomial divisions.

For the c class write 1+td=(t+1)(3t+1)vU² and 1+vd=(3t+1)Q². Pole cancellation makes U and Q polynomial. The same subtraction gives (t+1)P²−tQ²=1 with P=vU. Take w=√(t+1)+√t, so √(t+1)=(w+w⁻¹)/2, √t=(w−w⁻¹)/2. The Laurent polynomial P√(t+1)+Q√t has norm one under inversion, and therefore equals ±w^k. Its parity forces k odd. At t=−1/4 take w=exp(πi/6), so P vanishes exactly for k≡3 mod 6. Division by t is exact by evaluation at t=0. P_k is an integer polynomial in t. For k=3m with m odd, P_k is divisible over ℤ[t] by P₃=v, by the real part of the m-th power of P₃√(t+1)+Q₃√t. Thus the integer specializations are valid.

For the trivial class, 1+td=U², 1+vd=V² gives vU²−tV²=3t+1. Take w=√v+2√t and α=√v U+√t V. Then α is odd as a Laurent polynomial and its norm is

    α(w)α(w⁻¹) = (3w²+1)(w²+3)/(16w²).

The two quadratic factors are irreducible and reciprocal over ℚ. Unique factorization forces α to be ±w^{2j}(√v+√t) or ±w^{2j}(√v−√t). Inversion exchanges negative j with positive j on the other seed and leaves U² invariant. Multiplication by w² gives the stated recurrence.

## The remaining elliptic curve

For the signature of 1 use 1+td=(t+1)U², 1+vd=2(2t+1)V². Here U,V are polynomials. Put F=(t+1)(4t+1), G=2t(2t+1). Then F U²−G V²=F−G=3t+1. On y²=FG the function α=FU+yV has norm F(F−G). It has simple zeros at both roots of F, since V²=1 there, and at exactly one of the two unramified points above t=−1/3. It has no other finite zeros and no finite poles.

The change X=2/t, Y=2y/t² gives Y²=(X+2)(X+4)(X+8). The points at infinity of the quartic correspond to ±P=(0,±8). The zeros above F=0 have Weierstrass coordinates (−2,0),(−8,0), whose sum is T=(−4,0). The two choices above −1/3 are ±P+T=(−6,±4), as follows directly from the chord formula. Reduction at 5 and 7 gives 8 and 12 group elements. The rational torsion order divides 4, since each residue characteristic is coprime to the other group order. All four rational two-torsion points are present, so P has infinite order.

Write m,n for the orders of α at P and −P. The degree gives m+n=−3, and the elliptic sum of its principal divisor gives (m−n±1)P=O. The choice of the finite zero therefore determines m and n uniquely. One of F+y,F−y has the same finite zeros and hence the identical complete divisor. Their quotient is constant. Substitution into the norm equation makes this constant ±1, giving U²=V²=1 and d=1.

## Finite searches

At each t=1,…,192 the accompanying program takes seven positive steps from both trivial seeds, seven odd b powers, seven admissible c powers, and the coefficient 1. It checks every allowed triple against every positive x≤8192, its integral regular input, and the specialized Sadowski marks when present. There were 192,192 triples. In this range 191,941 had the two anchors only, 247 had three known marks, two had four and two had five. The five-mark controls are the original t=4 and t=47 curves. These counts do not bound inputs outside the tested sets.