# A uniform strict upper bound for the cubic logarithmic counting moment

Let A be a positive integer B₃ set, C(x)=#(A∩[1,x]), u(x)=C(x)/x^(1/3). There is an absolute constant K such that for every 1≤U<V,

    ∫_U^V u(x)³ dx/x ≤ [4/(5(1−(3/5)^(2/3)))] log(V/U)+K.

The coefficient is less than 2.772. The bound is uniform even when U is much larger than V/U, and it does not require any lower density hypothesis. It also bounds the third moment of every value occupation law in [LogOccupationLaws.md](LogOccupationLaws.md). For a positive-liminf candidate it therefore bounds the third moment of each corresponding rank law of n/f(n)^(1/3). In particular the lower cubic counting density of an infinite B₃ set is at most the cube root of the displayed coefficient. This does not imply that this density vanishes.

## Charging positive signed integers

Order three distinct actual values as a<b<c, with U<c≤V. Two of their signed forms are positive:

    s₋=c−(b−a),    s₊=c+(b−a).

Also include s₀=a+b−c whenever the three values come from one of the upper-half windows below. In that case it too is positive. All included integers, across every eligible triple and choice of the subtracted entry, are distinct. Indeed, equality of two signed sums x+y−z=x'+y'−z' gives equality of the multisets {x,y,z'}={x',y',z}. Since z is distinct from x and y, we must have z=z'. Removing it then identifies the unordered positive pairs, so the labeled signed triple is identical.

Charge an integer s its weight w(s)=1/max(s,U/2). All the charged integers lie in [1,2V]. The sum of their weights is at most log(V/U)+O(1), by splitting the harmonic sum at U/2. For each a<b<c,

    w(s₋)+w(s₊) ≥ 2/c.

If s₋≥U/2, this is the reciprocal arithmetic-harmonic inequality for c−(b−a),c+(b−a). If s₋<U/2 its weight is 2/U≥2/c by itself. Writing f(n) for the n-th value, the resulting base cost is at least Σ_(U<f(n)≤V) (n−1)(n−2)/f(n). It equals

    (1/3) ∫_U^V C(x)³ dx/x² + O(1).

To see this, the exact telescoping formula in LogOccupationLaws.md gives the integral as the corresponding sum of (3n²−3n+1)/f(n), plus u(U)³−u(V)³. The endpoint terms are bounded absolutely by the finite B₃ triple count. That same count gives f(n)≥n³/18, and Σ_n (6n−5)/f(n) is therefore bounded absolutely. This justifies the conversion uniformly in the band. The two base orientations alone already give coefficient 3.

## The additional positive orientation

Put D(x)=C(x)−C(x/2). For 2U≤x≤V (an empty range contributes zero), every three distinct values x/2<a<b<c≤x have c>U and s₀=a+b−c>0. They therefore contribute the third signed weight at least 1/c, since s₀≤c and U/2≤c. Each such unordered triple is charged only once. In the integral of binom(D(x),3) dx/x² that triple occurs over a subinterval of [c,2a], contained in [c,2c], which has weight at most 1/(2c). Thus the total cost of the extra orientations is at least

    2∫_(2U)^V binom(D(x),3) dx/x²
      ≥ (1/3)∫_U^V D(x)³ dx/x² − O(1).

The quadratic and linear corrections in the binomial have bounded integrals, since D(x)≤C₁x^(1/3) and ∫₁^∞ x^(−4/3)dx<∞. Restoring the short segment from U to min(2U,V) costs O(1). The three orientations consequently give the uniform inequality

    ∫_U^V [u(x)³+(u(x)−s u(x/2))³] dx/x ≤ 3 log(V/U)+O(1),   s=2^(−1/3).

Here the second cubed expression is nonnegative. Denote the first integral by I and the second by J. Translation in the log coordinate and the uniform bound on u show that ||u(x/2)||₃³=I+O(1) on the same band. Minkowski gives J^(1/3)≥I^(1/3)−s(I+O(1))^(1/3). For I≥1, the elementary concavity bound (I+C)^(1/3)≤I^(1/3)+C/(3I^(2/3)) shows J≥(1−s)³ I−O(1) (when the lower bound before cubing is negative, I is bounded in terms of the absolute constants). Bounded I is immediate as well. Substitution gives the intermediate coefficient 3/(1+(1−2^(−1/3))³).

The reciprocal comparison and the finite transfer can be checked without limits. No estimate here requires that the occupation law be ergodic or the counting quotient converge.

## Layering the middle point improves the coefficient below 2.84

Layering the same harmonic charges gives the intermediate coefficient

    300000000/105648831 < 71/25 = 2.84.

In this refinement charge every positive orientation a+b−c, in addition to the two always-positive ones. For 1/2<t<1 define

    g(t)=min(1, 2(2t−1)²/(1−(2t−1)²)),

and use g(t)=0 for t≤1/2. This is nondecreasing and takes values between 0 and 1. For c≥2U each sorted triple has a total charge at least (2+g(b/c))/c. If a+b>c its extra third weight is at least 1/c. Otherwise b>c/2 implies b−a≥2b−c, and the first two unclipped reciprocal weights equal (2/c)/(1−((b−a)/c)²). If the lower signed value is clipped, its weight 2/U alone is at least 4/c, which also suffices. For c<2U retain the base bound from the first part.

Fix a threshold 1/2<t<1 and put I=∫_U^V C(x)³ dx/x². The harmonic mass of triples having b>tc satisfies

    Σ_(a<b<c, 2U<c≤V, b>tc) 1/c
       ≥ I [1−3t^(2/3)+2t]/[6(1−t)] − O_t(1).

To prove it count the triples a<b<c≤x with b>tx for 4U≤x≤V. For each such triple the x-integral is supported in [c,b/t), of weight at most (1−t)/c. Write n=C(x), l=C(tx), m=n−l. At fixed x the count is binom(m,3)+l binom(m,2), differing from (n³−3nl²+2l³)/6 by O(n²). After integration the error is O(1), and restoring the range U≤x≤min(4U,V) costs O(1). The identity ∫ l³ dx/x²=tI+O_t(1) follows by substitution and boundedness of u at the endpoints. Hölder bounds ∫nl² dx/x² by I^(1/3)(tI+O_t(1))^(2/3)≤t^(2/3)I+O_t(1). This proves the inequality, including bands with V≤4U by enlarging the absolute remainder.

Set t_j=(j/500)³ for 397≤j≤463 and g_j=g(t_j), with g_396=0. A triple's additional gain g(b/c) is at least the sum of (g_j−g_(j−1)) over the thresholds t_j<b/c. Add the preceding harmonic lower bounds for each such increment. Comparing to the common upper budget log(V/U)+O(1) gives

    I ≤ 3 log(V/U)/(1+S)+O(1),
    S = Σ_(j=397)^463 (g_j−g_(j−1)) [1−3t_j^(2/3)+2t_j]/[2(1−t_j)].

All summands are nonnegative rationals. Flooring each separately after multiplication by 10^8 gives a total of 5648831 and hence S≥0.05648831. The formula for the last rational factor simplifies, with D=500, to (D−j)²(D+2j)/[2(D³−j³)]. For g_j write T=D³, e=max(2j³−T,0), den=T²−e² and use numerator min(den,2e²) over den. These integer formulas avoid any floating-point approximation. The comparison 71·5648831−4·10^8=1067001 is strictly positive. This proves the improved coefficient uniformly over every multiplicative band.

## Relation to finite signed counting

Erazo, López and Trujillo study the positive and negative orientations of sorted triples in finite B₃ sets, including the loss from signed values outside the ambient interval. The argument above uses capped reciprocal weights and sums across logarithmic bands. Its bound concerns an occupation moment of a single increasing set, whereas a finite extremal bound controls the size at each individual endpoint. [Erazo, López and Trujillo, *A combinatorial problem*, 2019, Section 1](https://revistas.unal.edu.co/index.php/recolma/article/download/85538/74109).

## A single exact square gives the stronger coefficient in the statement

The reciprocal-pair gain and the third orientation jointly supply at least

    (5/(2c))·max(1−3c/(5b),0)

above the base 2/c for every a<b<c with c≥2U. Set v=b/c. When v≤3/5 the bound is zero. When v>3/5 and a+b>c, its third positive orientation costs at least 1/c, while (5v−3)/(2v)≤1. Otherwise b−a≥2b−c>0 and the unclipped gain above the base is at least (2v−1)²/[2v(1−v)c]. This dominates the required (5v−3)/(2vc), since

    (2v−1)²−(5v−3)(1−v)=(3v−2)²≥0.

If the lower orientation is clipped, its weight alone is 2/U≥4/c, sufficient as before.

Set t=3/5. For each triple the integral over real x with c≤x<b/t is exactly max(1−tc/b,0)/c. Hence integrating the two-larger-points count from 4U to V now gives a lower bound for the sum of *the hinges themselves*. There is no loss through the coarser estimate of this integral by (1−t)/c. The polynomial count and Hölder argument above therefore give

    log(V/U)+O(1)
      ≥ I/3 + (5/12) I [1−3(3/5)^(2/3)+6/5]
      = (5/4) [1−(3/5)^(2/3)] I.

Rearranging yields 4/[5(1−(3/5)^(2/3))], approximately 2.771798, uniformly for all bands. This proof is independent of the numerical layer certificate above.
