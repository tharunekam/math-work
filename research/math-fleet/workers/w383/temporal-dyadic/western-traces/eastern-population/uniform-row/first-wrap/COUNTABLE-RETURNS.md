# A countability criterion for singleton first-wrap agreements

For the singleton Rule 30 space-time diagram x, write Φ(m) for the pair of sampled characteristic rows in DiagonalReturn.lean. Its odd-index sampled row is called A and its even-index sampled row B. The first coordinate B₀ is always black; A₀ is white. Each finite prefix is periodic in m with period a power of two, so Φ extends continuously to every dyadic integer α. Let E be the closed set of phases with A entirely white. Positive half-size agreements with a growing tested prefix have upper density at most the normalized Haar measure of E, by applying each fixed finite prefix test and then taking their decreasing limit.

The phase map is injective, even though the coordinate periods can grow at unequal rates. If α and β first differ in dyadic digit r, put e_r equal to the first front position that differs between rows 0 and 2^r. At that position, the front bit flips after a shift of 2^r and returns after 2^(r+1). This statement holds for every time and hence for the extended coordinate by continuity. The sampled A or B entry corresponding to e_r uses the same fixed time offset for both phases and distinguishes α from β. This uses the existing kernel theorems record_flip and before_record.

## Four observations suffice under a weaker premise

For a positive lag d, let S_d consist of the infinite anchored B rows for which (A,B)=(0,B) has A identically white after d, 2d and 3d ticks of the backward diagonal update. Suppose S_d is countable along lags d with arbitrarily high power-of-two divisibility. Then the singleton first-wrap agreement set has upper density zero.

Indeed, compare the four dyadic phases α, α−d, α−2d and α−3d. Their joint membership in E would place the B row of Φ(α) in S_d. Since its other row is fully white and Φ is injective, their joint event is countable and therefore has Haar measure zero at each of those lags. For any measurable E, translations by d with increasingly many trailing zero bits converge to the identity in measure: approximate E by a union of cylinders of fixed finite precision. Thus the measure of the fourfold event converges to the measure of E along the given lags. It follows that E has measure zero.

It is enough more generally for those intersection measures to tend to zero. One finite test counts the Q_d(K) anchored B words on positions 0,…,K admitting all four observations on that prefix. Put r(K)=#{s:e_s≤2K}. The joint A/B prefix witnesses the first difference of each phase pair that differs in one of the first r(K) dyadic digits. On the fourfold event A is fixed, so a B prefix can represent at most one residue modulo 2^r(K). Consequently the fourfold Haar measure is at most Q_d(K)/2^r(K) for every K. This bound can permit many returning profiles. Countability also works without any finite-complexity growth hypothesis.

## Exact finite computations

`multiple_four_returns.js` gives a complete two-sided classification for the dyadic lags d=4, 8, 16. The tested phases here have arbitrary initial two-sided B, with A initially all white.

|d|Initially allowed d-bit words|After first-return pruning|Compatible 3d-bit words|Final periodic states|
|-:|-:|-:|-:|-:|
|4|11|8|85|9|
|8|139|34|804|9|
|16|33,707|141|3,314|21|

To justify the shorter computation, any allowed infinite word first has every d-bit window in the trimmed graph for A_d=0. Extending only those paths enumerates every possible length-3d window for the simultaneous three later tests. The first-track bit at the next site never uses its own initial B bit; this follows by induction because the update of A at a site uses only its own previous A and the pair to its west. Testing each remaining word and pruning once more therefore retains every bi-infinite solution. All final vertices have one successor, and every listed periodic model passes. The checker also follows each final model under repeated d-tick updates until recurrence, proving that it continues to pass indefinitely.

At d=4 and d=8, the models are the two constants, the two alternating phases and the five translations of repeated 10010. At d=16 add the four translations of 0111 and eight of 10010000. The latter has period four when sampled every sixteen ticks. The one-sided anchored dynamics embeds by setting both tracks identically zero west of the fixed black B₀. Such a two-sided profile cannot be one of these nine or twenty-one periodic profiles, so no anchored input passes all four observations at each of the three tested lags.

These finite classifications are direct integer computations. Independently the full de Bruijn graph at d=4 gave the same nine profiles, and direct enumeration over all 2^24 local words at d=8 gave the same nine. The general countability premise requires unbounded dyadic divisibility and remains open. Even a proof of sparse first-wrap agreements still requires control of the signed cyclic diagonal to reach the prize theorem.

## Record speed and spatial entropy

Let h(d)=limsup_K log₂(1+Q_d(K))/K and let L=liminf_r e_r/r. For finite L the inverse counting relation gives limsup_K r(K)/K=2/L. Indeed eventually e_s≥(L−ε)s, which supplies the upper bound, while taking K=ceil(e_s/2) on a subsequence realizing L supplies the reverse inequality. Strict growth of e_s ensures L≥1.

If E had positive Haar measure, every d with sufficiently high dyadic divisibility would give a fourfold intersection of measure at least μ(E)/2. The finite-prefix bound above then gives Q_d(K)≥(μ(E)/2)2^r(K) at every width. In particular h(d)≥2/L at every such lag. Thus, for any finite L, it suffices to find lags of arbitrarily high dyadic divisibility at which h(d) stays strictly below 2/L. The test allows positive spatial entropy in the returning words. A sequence of h(d) tending to zero would suffice for every finite L, even without a bound on L close to two. None of the finite lag computations proves this asymptotic property.
