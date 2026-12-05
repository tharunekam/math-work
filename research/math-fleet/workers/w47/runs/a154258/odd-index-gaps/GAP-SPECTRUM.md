# The exact limiting spectrum of all macroscopic Fibonacci-shift gaps

Write S for every admissible integer shift F_s+F_t² with s,t≥2 and at least one of F_s,F_t odd. With φ=(1+√5)/2 and λ=φ⁶, define the closed set

    E = {φ^a + φ^(2b)/√5 : a,b ∈ ℤ ∪ {−∞}, admissible}.

Put φ^(−∞)=0. With two finite indices, admissible means 3∤a or 3∤b. One or two missing indices are always admissible. Multiplication by λ carries E bijectively onto itself by (a,b)↦(a+6,b+3). Every locally bounded sequence of its points has a convergent subsequence in E, since both exponents are bounded above and can be taken separately constant or decreasing to −∞. A missing exponent can always be approximated by integers away from the forbidden congruence class. Thus E is precisely the closure of its finite-index points.

## Global approximation, with sharp constant

The ordinary Hausdorff distance between S and E/√5 on the entire real line is exactly 2. The same bound works uniformly at arbitrarily large abscissas. For n≥2, Binet's formula gives

    |F_n−φ^n/√5| = φ^(−n)/√5 < 1,
    |F_n²−φ^(2n)/5| = |−2(−1)^n+φ^(−2n)|/5 < 1.

Every actual shift has a point of E/√5 within 2. Conversely, replace each missing index, or any exponent below 2, by 2. The corresponding component of E/√5 is below 1 and F₂=F₂²=1. Clamping preserves admissibility because the newly chosen index is 2. If neither component was clamped, the original parity test is the periodic identity 2∣F_n iff 3∣n. The two component errors add to at most 2. Equality follows at the model origin because min S=2.

## Exact limiting ratios

Let consecutive shifts x<y tend to infinity. The set of limits of y/x greater than 1 equals precisely the ratios v/u over complementary intervals (u,v) of E in the one compact interval [1,λ]. Both bounding rails 1 and λ belong to E.

To see forward inclusion, choose j so √5 x/λ^j belongs to [1,λ), and pass to a convergent subsequence. The nearest rail above x bounds √5 y/λ^j by λ+o(1) unless x itself approaches λ. In that case the pair can cross λ only by o(1) on its left; E has points arbitrarily close above λ (use exponent 6 and b→−∞ through 3∤b), and the limit ratio is 1. More explicitly, boundedness of y/x also follows by applying the Hausdorff estimate to the rail 2 log-periods above x. Every subsequential endpoint belongs to E by the uniform approximation. An interior point of E would produce an actual intermediate shift within 2√5/λ^j, contradicting consecutiveness. Normalizing a gap across a cell boundary is unnecessary because the boundary rail itself is a point of E. Conversely every model interval (u,v) produces a sequence of consecutive actual gaps approaching its ratio. The midpoint of λ^j(u,v)/√5 lies in an empty interval obtained by deleting error 2 at either end. Take the last actual shift below that midpoint and the first above it. Their distances from λ^j u/√5 and λ^j v/√5 are at most 2.

This also proves all limiting ratios above 1 lie in ℚ(√5): every model endpoint is an explicit element of the displayed set. For every δ>0 only finitely many are above 1+δ, by disjoint interval lengths in the compact fundamental interval. The complement endpoints and component-to-consecutive-gap argument do not use any assumption on primes.

## Certified complete spectrum above 1.01

Run `node gap-spectrum.cjs`. The 40-level truncation includes both rails and all pairs with a,b≥−40. The largest a allowed in this cell is 6. The largest b is 3, since φ⁸/√5>φ⁶. For a<−40, an omitted point lies in a right interval of width φ^(−41) next to a squared rail; for b<−40 the width is φ^(−82)/√5 next to a linear rail. If both exponents are omitted the point is below 1. The verifier compares every large consecutive finite pair against all such right intervals, using exact quadratic integer arithmetic. Between two adjacent truncated points whose ratio is ≤1.01, inserting further points cannot create a larger ratio. This exhausts all real exponents in the definition.

Exactly 45 disjoint complementary intervals in [1,φ⁶] have ratio greater than 1.01. They realize 21 distinct numbers. The three largest distinct accumulation points are (2+φ)/3, (3+φ)/4 and (42+23φ)/71. The fourth is (−3+23φ)/31 and the fifth is (4+5φ)/11. All 45 intervals, all representations of their endpoints within the truncation, and each simplified quadratic ratio are recorded in the JSON. The first two agree with the separate all-scale exact classifications and their finite exceptions.

This identifies the complete limiting spectrum of the shift gaps, including higher classes which depend on the parity of the index shell. It supplies no primality information about translations into these intervals. The original assertion about integers outside the full prime-plus-shift sumset remains open here.
