# A uniform strict upper bound for the cubic logarithmic counting moment

Let A be a positive integer B₃ set, C(x)=#(A∩[1,x]), u(x)=C(x)/x^(1/3). There is an absolute constant K such that for every 1≤U<V,

    ∫_U^V u(x)³ dx/x ≤ [3/(1+(1−2^(−1/3))³)] log(V/U)+K.

The coefficient is strictly below 3. The bound is uniform even when U is much larger than V/U, and it does not require any lower density hypothesis. It also bounds the third moment of every value occupation law in [LogOccupationLaws.md](LogOccupationLaws.md). For a positive-liminf candidate it therefore bounds the third moment of each corresponding rank law of n/f(n)^(1/3). In particular the lower cubic counting density of an infinite B₃ set is at most the cube root of the displayed coefficient. This does not imply that this density vanishes.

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

Here the second cubed expression is nonnegative. Denote the first integral by I and the second by J. Translation in the log coordinate and the uniform bound on u show that ||u(x/2)||₃³=I+O(1) on the same band. Minkowski gives J^(1/3)≥I^(1/3)−s(I+O(1))^(1/3). For I≥1, the elementary concavity bound (I+C)^(1/3)≤I^(1/3)+C/(3I^(2/3)) shows J≥(1−s)³ I−O(1) (when the lower bound before cubing is negative, I is bounded in terms of the absolute constants). Bounded I is immediate as well. Substitution proves the strict coefficient stated above.

The reciprocal comparison and the finite transfer can be checked without limits. No estimate here requires that the occupation law be ergodic or the counting quotient converge.
