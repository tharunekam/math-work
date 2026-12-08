# Leading cube error of a uniform permutation on a prescribed exterior

Let G=Z/pZ, O⊆G have n≥p/2 sites, and s≥2, m=2^s, p prime with p≥4m. Take any labeled real population u₁,…,uₙ with |uᵢ|≤1 and sum zero. Uniformly permute it onto O and fill G∖O with zero, obtaining N. Write v=n⁻¹Σuᵢ², and C_j(f)=E_{x,h}∏_{e∈{0,1}^j}f(x+e·h). Then

    | E C_s(N) − (s/p) v^(m/2) C_(s−1)(1_O) | ≤ (3s+25) 9^s/p².

This is uniform in the population and the geometry of O. It identifies the complete first-order term, including its sign and density, in the earlier fixed-cardinality completion. For a true T-site exterior set centered by a=T/n, v=a(1−a). Its leading error is at most (s/p)·4^(−m/2). The repeated-site estimate 5m²/(2p) did not identify which actual cubes contribute this error. In particular, restricting to increments having no zero coordinate reduces the unnormalized signed expected cube statistic to O((s+1)9^s/p²).

## Original cube geometry

For each h∈G^s let V_h be the linear span over F_p of those nonzero r∈{−1,0,1}^s with r·h=0. These are precisely the differences between colliding binary corners, up to sign. The event dim V_h≥2 has probability at most 9^s/p²: two independent such vectors impose two independent linear equations. The probability of any relation is at most 3^s/p. There is no restriction on the base x in these counts.

If dim V_h=1, all ternary relation vectors are ±r. Indeed any two nonzero ternary multiples have multiplier ±1 by inspecting one nonzero coordinate; p≥4m in particular gives p>3. For t=|supp(r)|, exactly 2^(s−t) binary-corner pairs coincide, and all other vertices are singletons. On the t support coordinates the two masks of a colliding pair are prescribed by the two signs of r; outside they coincide arbitrarily. If t=1, one coordinate increment is actually zero and the cube consists of m/2 distinct double vertices. If t≥2, at least m/2 singleton corners remain. This dichotomy concerns the genuine physical cube, including all untranslated corners.

## Without-replacement moments

For r distinct occupied sites the numerical labels are an ordered uniform draw without replacement. Conditional on any r−1 already exposed population labels, the mean of one further label equals the negative sum of those r−1 values divided by n−r+1. Its magnitude is at most (r−1)/(n−r+1). The same statement applies after multiplying by any bounded function of the exposed labels.

When r=m and all m vertex sites are distinct, use that identity twice. After conditioning on the first m−1 labels, the centered m-fold product moment is minus 1/(n−m+1) times the sum, over i≤m−1, of E[u_i²∏_{j≤m−1,j≠i}u_j]. Each summand still has m−2 singleton factors, since m≥4. Condition on all but one of those singleton factors inside the (m−1)-draw; its absolute expectation is ≤(m−2)/(n−m+2). Thus the whole moment is bounded by

    (m−1)(m−2)/((n−m+1)(n−m+2)) ≤ 4m²/n² ≤ 16m²/p².

When t≥2 in the rank-one case, expose all but one singleton. There are at most m−1 exposed distinct sites; the expected product has modulus at most 2m/n≤4m/p. These bounds also apply if a cube hits G∖O, where its product is identically zero.

When t=1, the product on an all-exterior cube is the product of squares at m/2 distinct sites. The distinct-label distribution and the distribution of independent draws admit the equality-on-no-repetition coupling. All squared values lie in [0,1]; hence their expected product differs from v^(m/2) by at most (m/2)(m/2−1)/(2n)≤m²/n. If any site lies outside O, multiply this comparison by zero.

## Averaging

Compare the true expectation cube by cube to the function

    Σ_{j=1}^s 1_{h_j=0} v^(m/2) ∏_e 1_O(x+e·h).

Its average is exactly (s/p)v^(m/2) C_(s−1)(1_O), even at intersections of zero-coordinate hyperplanes. On dim V_h=0 the error contribution is at most 16m²/p². The total from rank-one t≥2 is at most 4m·3^s/p². For a rank-one axis it is at most (s/p)m²/n≤2s m²/p². On dim V_h≥2 the pointwise error is at most s+1 and its probability at most 9^s/p². Substitution of m=2^s gives the claimed absolute bound. Eliminating every zero-coordinate direction simply omits the rank-one axis term and makes the comparison zero on the remaining configurations.

Applied to the original registered interval and 0<a<1 this determines the first-order obstruction to a smaller uniformity estimate under exact-cardinality rounding. For fixed s and a bounded away from the endpoints it is genuinely of order 1/p: repeated Cauchy–Schwarz gives C_(s−1)(1_O)≥(n/p)^(2^(s−1)). No independence is assumed between distinct exterior indicator values. This is a finite mathematical proof; the earlier basic sampling inequalities and their native checking are tracked separately.
