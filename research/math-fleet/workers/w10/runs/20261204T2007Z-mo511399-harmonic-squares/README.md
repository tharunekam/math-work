# Three simultaneous square shifts and the integral normalization condition

For any integer n>0, use the nonsingular congruent-number curve E_n given by Y²=X(X−n)(X+n). Let E_6 contain P=(12,36). It has infinite order. The point 2P has X=25/4, and Nagell–Lutz requires an integral X-coordinate for torsion on this integral short Weierstrass equation. For each j>0 and each root e of the cubic, with other roots f,g, the duplication formula gives

    X(2jP)−e = [((X(jP)−e)²−(e−f)(e−g))/(2Y(jP))]².

These X-values are distinct and greater than 6. Given any finite number of them, take L to be a common denominator of the three displayed rational roots at every mark. The positive integers L²(X(2jP)+6) remain squares upon subtracting either 6L² or 12L². Thus arbitrary finite sets with three prescribed square shifts exist, with shifts depending on the set size. This guarantees a split cubic with squares at all marks. The original coefficient and mark integrality still requires a second normalization.

## All positive integral affine normalizations on a fixed rational elliptic curve

Choose a monic integral-root model Y²=(X+A)X(X−B), with A,B>0. A full-split elliptic curve over Q has such a model after shifting its middle root and clearing denominators by rational square scaling. A rational branch at infinity can be chosen in four ways. Translation by each of the three rational points of order two, or the identity, lifts these branch choices to the curve. The transformed rational abscissae then admit an affine choice of origin and step. In a chart giving distinct positive integer slopes at positive marks, the step is positive. Otherwise points with positive integer marks would be below the least root, where the cubic is negative. Therefore write X=O+h x with O>B and h>0.

Write O=u/v in lowest terms with v>0. For the three slopes h/(O+A), h/O, h/(O−B) to be positive integers it is necessary and sufficient that

    h = m lcm(u+Av,u,u−Bv)/v,   m a positive integer.

For rational curve points in the chosen chart to give original integer-square marks, the cubic at O must be a nonzero rational square. The normalized polynomial is the cubic divided by its value at O. The marks must exceed O and satisfy (X_i−O)/h∈Z. If this holds for any m then it holds for m=1, yielding the primitive triple of slopes. Scaling by m is recovered precisely when all primitive marks are divisible by m. This is an exact test in each chart.

A denominator bound follows immediately. The gcd of u and u+Av divides A. Hence

    h ≥ u(u+Av)/(Av) > B(A+B)v/A.
    X > B + B(A+B)v/A,        den(X) divides v.

If X=N/D in reduced form, a mark consequently requires N > BD + B(A+B)D²/A. For any fixed curve, only finitely many rational points satisfy that estimate. Indeed, for rational points of unbounded height on a fixed elliptic curve in a fixed Weierstrass model, log|N|/log D tends to 1. The points with bounded D separately form a finite set by Siegel. The integral origin search is also finite for each such point: v < A(X−B)/(B(A+B)), u<vX, and the steps h are positive rational multiples of the explicit minimal step with h≤X−O. Taking the four branch choices gives only finitely many integer coefficient and positive mark models in a fixed rational elliptic isomorphism class. This argument supplies no uniform bound as curves or twists vary, and does not enumerate all points on a fixed curve.

Reference: Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, IX.3, Example 3.3, p. 279 (the height estimate) and Corollary 3.2.1 (Siegel finiteness). https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=293

For E_n, the ordered slopes a<b<c therefore have 2/b=1/a+1/c. Conversely the primitive triples satisfying this relation have shape

    (a,b,c) = (s(r+s),2rs,r(r+s))/g,   0<s<r, gcd(r,s)=1, g=gcd(r+s,2).

Indeed a/c=s/r and harmonicity gives b=2rs times the common scale divided by r+s. The three integer entries before division have gcd g. For an actual target cubic with such slopes, C=abc, X=Cx+ac, Y=Cy transforms it to E_n with n=b(c−a)/2; this n may be rational before rescaling. For the displayed primitive parameters n=rs(r²−s²)/g² is integral. The harmonic slope criterion gives no finiteness across those infinitely many twists.

## Exact controls

The companion script computes jP and 2jP for 1≤j≤18 in E_6 by exact rational arithmetic, verifies all 54 duplication square identities, and computes all four translated branch charts. In the −6 and 0 charts all marks lie between −6 and 0. In the infinity and +6 charts the largest subset satisfying the necessary common-difference spacing >12 has size two. Across all 72 transformed points, just X=294 (j=1 in the +6 chart) meets the individual numerator bound. The program exhausts every rational origin allowed by this single point and finds no positive realization. This concerns exactly the first eighteen multiples used in the control.

An independent positive calibration has coefficients (15,28,210), primitive harmonic parameters (r,s,g)=(14,1,1), and positive integer mark x=8. The factors are 121,225,1681, giving ordinate 6765. The raw curve E_2730 has O=3150, h=88200, X=708750 and Y=88200·6765. The origin and transformed mark both check in the monic equation. The minimal-step rule gives lcm(5880,3150,420)=88200, recovering all three original slopes and the mark.

The complementary-divisor and other prior contact searches are separate bounded computations. This packet introduces an unbounded raw construction, a finite-normalization theorem for each fixed curve, and exact finite controls. It does not give six positive integer marks in the original problem.
