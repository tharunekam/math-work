# A uniform strict upper bound for the cubic logarithmic counting moment

Let A be a positive integer B₃ set, C(x)=#(A∩[1,x]), u(x)=C(x)/x^(1/3). There is an absolute constant K such that for every 1≤U<V,

    ∫_U^V u(x)³ dx/x ≤ (400000000/144522407) log(V/U)+K.

The displayed rational coefficient is less than 2.768. The bound is uniform even when U is much larger than V/U, and it does not require any lower density hypothesis. It also bounds the third moment of every value occupation law in [LogOccupationLaws.md](LogOccupationLaws.md). For a positive-liminf candidate it therefore bounds the third moment of each corresponding rank law of n/f(n)^(1/3). In particular the lower cubic counting density of an infinite B₃ set is at most the cube root of the displayed coefficient. This does not imply that this density vanishes.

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

## A single exact square gives a coefficient below 2.772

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

## Optimal nonnegative mixtures of middle-point hinges

The strongest constant from the bounds on the single angular variable b/c and nonnegative mixtures of the preceding integrated hinges is

    3/(1+J/2),  J=∫_(3/2)^2 [s/(s−1)³] [1−3s^(−2/3)+2/s] ds,

approximately 2.767113. A three-hinge rational lower certificate below already gives I≤(400000000/144522407)log(V/U)+O(1)<2.768 log(V/U)+O(1).

Here is the pointwise optimization behind this assertion. Put z=c/b≥1. For 1≤z<2, a positive third orientation gives a gain ≥1/c. When that orientation is nonpositive the reciprocal-pair gain, in units of 1/c, is at least

    F(z)=(2−z)²/[2(z−1)] = (z−3)/2 + 1/[2(z−1)].

Define H(z)=(5−3z)/2 for 1≤z≤3/2, H(z)=F(z) for 3/2≤z≤2 and H(z)=0 for z≥2. The preceding square identity shows that the first segment is below the true gain in both cases. On the second segment F(z)≤1/4≤1, so it too is a valid bound; clipping is harmless for c≥2U. The resulting H is convex with continuous first derivative, with H(2)=H'(2)=0 and second derivative 1/(z−1)³ on (3/2,2). Consequently

    H(z)=∫_(3/2)^2 s/(s−1)³ · max(1−z/s,0) ds.

This is the maximal convex lower bound using only z. At z=1 its endpoint bound of 1 is approached by taking a,b,c close together relative to c. For 3/2≤z<2 the lower envelope F(z) is approached by a/c=1−b/c (or from below, if the integer value zero is excluded from the positive signed charge); when z≥2 two equal or arbitrarily close small positive terms yield zero extra gain. Convexity then forces any such lower bound to lie below the chord from z=1 to z=3/2, whose endpoints H attains. Statements about endpoint attainment here are for the universal pointwise arithmetic comparison, prior to applying constraints on the collection of triples.

For each fixed s in the integral the harmonic two-larger-points count bounds the total max(1−(c/b)/s,0)/c from below by I[1−3s^(−2/3)+2/s]/6−O(1). Its error is uniform for s∈[3/2,2], as the dilation, endpoint, and Hölder estimates above use parameters in this compact range. Integrate and add the base charge I/3. This gives the coefficient stated at the beginning of this section. The positive-sign integrand can also be written 3w²(w+2)/[(w−1)(w²+w+1)³] after w=s^(1/3).

A short arithmetic certificate avoids numerical integration. Use the maximum of zero and the three tangent lines to F at z=11/6,5/3,3/2, extended by the established lower comparison on [1,3/2]. This convex lower polygon equals the sum of λ max(1−tz,0) over

    (λ,t) = (21/50,11/21), (141/200,27/47), (11/8,7/11).

The representation follows by subtracting successive tangent slopes and intercepts, or by expanding the pieces at their crossings. For these t, upper bounds for 10⁶t^(2/3) are respectively 649804,691052,739839, each checked by cubing positive rational numbers. Thus Σ λ[1−3t^(2/3)+2t]≥33567221/200000000, giving the claimed rational bound. This optimizes the middle-point method only; it does not claim a sharp bound on B₃ counting moments.

## Stability and a strict universal gap from the angular coefficient

There is an absolute δ>0 for which the limsup of the cubic log-band averages over **all** integer B₃ sets and bands with log(V/U)→∞ is at most 3/(1+J/2)−δ. Here J is the angular integral above. This strictness argument does not supply a numerical δ.

For a limiting invariant tangent law Π write Z=μ([0,1]) and Z_t=t^(−1/3)μ([0,t]), with common third moment M. Retaining the mixed term in the two-larger-points calculation instead of immediately applying Hölder gives

    1 ≥ (2+J)M/6
        + (1/2) ∫_(3/2)^2 [s/(s−1)³] t^(2/3) [M−E_Π(ZZ_t²)] ds,
        t=1/s.

Indeed the limiting mean of C(x)C(tx)²/x is t^(2/3)E(ZZ_t²), while both pure cubes give M and tM. Every term is bounded uniformly, so passage through the compact s-integral follows by dominated convergence. This argument applies to bands from a varying family of B₃ sets: the triple upper count is uniform, and scaled measures in the integral have subsequential empirical limits on a common compact closure. All fixed finite cutoff scales have negligible log-frequency as the bands grow. Consequently the limits are supported on accumulation points with scales going to infinity. The finite signed capacity passes to each such point by the same atom-removal and vague-limit argument as in [StationaryTangents.md](StationaryTangents.md). Dilation invariance holds by endpoint telescoping. Thus the recurrence and absolute-continuity exclusion in [UnconditionalStationaryTangents.md](UnconditionalStationaryTangents.md) apply to this varying-family law as well. The quotient tests are continuous at its atomless tangents and uniformly bounded by the triple count.

The nonnegative defect admits the exact identity

    3[M−E(ZZ_t²)] = E[(Z−Z_t)²(Z+2Z_t)] ≥ E|Z−Z_t|³.

If there were no strict universal gap, a sequence of sets and bands approaching the angular coefficient would yield M=3/(1+J/2)>0. Its integral defect must vanish. Hence for almost every μ, r^(−1/3)μ([0,r]) equals μ([0,1]) for Lebesgue-almost every r∈[1/2,2/3]. The equality extends to every r in this interval by continuity. Invariance under each positive rational dilation, followed by continuity once again, implies that v_μ(x)=x^(−1/3)μ([0,x]) satisfies v_μ(xr)=v_μ(x) for all x>0 and all r∈[1/2,2/3]. Ratios of two such r contain an open neighborhood of 1; products of that neighborhood cover the positive half-line. Thus v_μ is constant. The corresponding tangent has cumulative mass Zx^(1/3) and, for Z>0, the absolutely continuous density Z/(3x^(2/3)). Stationary singularity forces Z=0 almost surely, contradicting M>0. This proves the strict gap. In particular any possible positive-liminf profile must have actual dilation variation at a positive set of these ratios.

## An explicit modulus for the strict stability gap

The gap above can also be made effective on the stationary ensembles using only signed capacity. Write W=2^40003 and

    δ₀=1/[17·48³ W⁴ (1+8log W)³].

Then every such cubic moment satisfies M≤max(2,(6−δ₀)/(2+J)). This exceeds the strength of the strictness argument only in providing a fully specified constant; the loss is extremely small. In particular any sequence of growing bands, even for varying B₃ sets, satisfies the same limiting upper bound by compactness.

For h∈ℝ define d(h)=||Z−Z_(exp h)||_(L³(Π)). Dilation invariance makes d even and subadditive. With I=[log(3/2),log 2] put E=∫_I d(h)³dh. The stability inequality and its cubic defect yield

    (2+J)M+E ≤ 6,

since after s=e^h the coefficient of d(h)³ is at least s^(4/3)/(s−1)³≥1. For |v|≤|I|/2 average d(v)³≤4[d(h)³+d(h−v)³] over h∈I∩(I+v), of length ≥|I|/2>1/8. It follows that d(v)≤4 E^(1/3). Splitting a general h into at most 1+8|h| such increments gives

    d(h) ≤ 4(1+8|h|) E^(1/3).

The elementary triple count gives 0≤Z³≤18. If M≥2, the event Z≥1 therefore has probability at least 1/17. Every tangent on this event must have |Z_r−Z|>1/(12W) for at least one integer 1≤r≤W. To see this, suppose all the reverse bounds hold. For each 1≤j<W the interval [j,j+1) has μ-mass at least

    (j+1)^(1/3)−j^(1/3) − 2(j+1)^(1/3)/(12W)
       ≥ 1/[6(j+1)^(2/3)].

Here the tangents are atomless. For each R=2^k, 0≤k<40000, and integers R≤i,j<2R, take the three unit intervals starting at i,j,i+j. All the resulting signed triples x+y−z lie in (−2,3). Their product boxes are disjoint for different i,j or k, and on one shell their total product mass is at least R²/[6³(4R)²]=1/3456. Summing gives more than 10, contradicting the signed upper bound 2|(−2,3)|=10. Thus the claimed finite variation witness exists.

The union bound over r and Markov's inequality now give

    1/17 ≤ W (12W)³ [4(1+8log W)]³ E.

This is E≥δ₀, as claimed. In particular J<1 (use 1−3t^(2/3)+2t≤2−3·2^(−2/3)<1/5 for 1/2≤t≤2/3 and ∫_(3/2)^2 s/(s−1)³ ds=5/2), so the bound strictly improves on 6/(2+J) in both cases.
