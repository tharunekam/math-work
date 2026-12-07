# Unrestricted middle digits and arithmetic progressions in the high second word

Work in the narrow positive-exponent setting of @kamijyojapan's W403 reduction. Retain the forced words and notation of [ThirdWordHighBands.md](ThirdWordHighBands.md): z=2^e w is the second ordinary forced word, w positive odd, d=R−e>0, s=e−1≥R/2, e≥6. If M=2^R, the normalized exceptional mask is 7+2^s a, with 0<a<2^d and a≡−w/21 (mod 2^d). The ordinary first word contains 3a at the same shift. For 0≤i<d the third ordinary word supplies the bits of F(−w/21)+c, beginning at index 2s−R inside that word, with 0≤c≤96. Here F(q)=−3q²−6σ(q)+σ(3q), and σ spreads bit i to position 2i in the 2-adic expansion. The respective physical exponent weights are R+s+i for a and 3a, and 2(R+s)+i for the third stream. The remaining fixed low bits, 7 versus 21, have positive ordinary-minus-exceptional area; other ordinary bits can only help. The exceptional cardinality is ≤d+3.

Let m be the bit length of w and k=min(d,2m). If the low h bits of w agree with either 1 or −1 modulo 2^h, put H=min(h,k); h=0 is always permitted. Then any equality would satisfy the following universal necessary condition, with no sparsity or spacing restriction on any other bit:

    ΣS−ΣT ≥ R[(41/28)H − (k−H) + (8/7)(d−k) − 4000].       (1)

In particular, for any fixed ε>0 and all sufficiently large d, either m≤(4/15−ε)d or h≥(28/69+ε)d suffices to exclude equality (for the second sufficient condition use the full initial interval directly if h>k). The bit-length conclusion strengthens d/24 without hypotheses on the middle. All words w=2^m−1 are excluded for every length. More generally, for every 1≤r≤5 and k₀≥1, all words w=1+2^r+…+2^((k₀−1)r) are excluded for every position of their last mark in the available word. The final zeros may have any length. The original odd-cardinality conclusion at small d invokes the known [hundred-million narrow theorem](../leading-term/hundred-million/HundredMillion.md). These partial obstructions do not settle unrestricted H2.

## One-sided bound on arbitrary middle digits

Write y=3x=x+2x. If x_i−y_i=1, then x_i=1, y_i=0, and the sum of x_i, the previous input bit and the carry-in must be two. The next state has previous input 1 and carry-in 1. Then y_(i+1)=x_(i+1), so a loss of one cannot occur on consecutive sites, regardless of the neighboring unknown bits. On an interval of length l the loss in weighted area is at most 2R ceil(l/2)≤R(l+1), since R+s+i≤2R. Discard the nonnegative third-word contribution in this interval. The bound applies equally to the finite truncations because low bits of 3x do not depend on higher bits.

## Full phase after twice the bit length

Let q=−w/21. The rational 2-adic digit recurrence sends numerator n to (n−D(n mod 2))/2 for odd denominator D. After m bits the states of q and 3q already lie in [−D,−1] for D=21,7 respectively, because −2^m<−w<0. Their tails are periodic with periods dividing 6. The spread of each tail is a real rational in [−1/3,0] (write its periodic block over 1−4^period). Thus |σ(q)| and |σ(3q)| are ≤4^m/3. A common odd denominator for F(q)+c divides lcm(147,4^6−1)=28665, which divides 2^84−1. Its real absolute numerator in that denominator is <2^(2m+21): |F(q)+c|≤3·4^m+96≤27·4^m for m≥1. Consequently its period has begun by 2m+21, since the numerator recurrence by then reaches [−D,0].

Only w mod 147 is needed for full densities. Increasing positive w by 147 subtracts 7 from q and 21 from 3q; their binary tails agree before and after this change, even when the arguments are negative integers. Their spread differences are integers. The quadratic change in −3q² is also integral, so F changes by an integer. All 147 base representatives have nonintegral F, hence adding c or this integer leaves the eventual third density unchanged. The included exact recomputation finds full denominators 3,15,441,5733.

Let δ be the digit density of 3q minus that of q, and ρ the density of F(q)+c. For all 147 full phases the replay checks 2ρ+δ≥0 and

    (3/2)(2ρ+δ)+(1/2)min(0,ρ+δ) ≥ 8/7.

This is a lower bound, in units R, on the actual ideal density weight (2ρ+δ)(R+s)+i(ρ+δ), since s≥R/2 and i≤R/2. On any subinterval in the periodic part, the prefix count error for each of the three streams is at most 84. Summation by parts bounds the weighted error by 9·84R in total: for the two first-word weights use endpoint weight plus interval length ≤5R/2 apiece, and for the third ≤4R. On the ≤21 initial nonsaturated sites after 2m, reverting from promised full credit to the arbitrary one-sided bound costs <50R. Thus a cost 900R suffices to use the settled lower bound (8/7)R(d−k) on the whole terminal interval.

## Low-prefix specialization

For a fixed sufficiently long initial prefix it is legitimate to replace the 2-adic q by any congruent rational modulo 2^h in all three streams: low bits of σ(q), σ(3q) and q² depend only on these low bits. If w≡±1, the corresponding q is ∓1/21. Both have δ=0 and third density 41/84. Their period lengths divide 84, including after any permitted integer carry. For both phases, periodicity has begun after 24 bits (the absolute reduced numerator of F(±1/21)+c is <2^24; F values are −19100/5733 and −88/5733). Weighted prefix credit is ≥(41/28)RH−1200R by the same count discrepancy estimate. Together with the arbitrary middle and the full terminal interval this proves (1) with room.

In an arithmetic progression of spacing r put m=(k₀−1)r+1, so w agrees with −1/(2^r−1) modulo 2^(k₀r), in particular modulo 2^m. The first m positions therefore follow the rational q_r=1/[21(2^r−1)]. The replay computes the following exact initial credits and third periods:

|r|1|2|3|4|5|
|---|---:|---:|---:|---:|---:|
|Credit in units R|41/28|103/84|1031/686|29/21|6941/4340|
|Third period|84|252|4116|2520|13020|

All ≥6/5. For all 97 carries in every row, the absolute numerator is <2^200 and the earlier input streams have also settled by then. Prefix discrepancy is bounded by 13020+200 per stream throughout. Replacing the initial part by ideal credit thus costs ≤9(13020+200)R. With the settled-terminal and arbitrary-middle budgets above, 150000R bounds the entire error. If 2m≤d, total main credit is at least R[(6/5)m−m+(8/7)(d−2m)]≥Rd/10; if 2m≥d it is ≥R[(6/5)m−(d−m)]≥Rd/10. For r=1 the coefficient 41/28 gives the sharper minimum 13Rd/56 in the two cases. For d≥2^26 the area surplus exceeds (d+5)log₂(d+5), strictly contradicting the moment equality by its leading-factorial bound. For smaller d the earlier unconditional narrow-cardinality result applies.

This proof uses no oracle or new checker action. The standalone arithmetic verifier recomputes the endpoint tables from rational digit recurrence, checks every permitted carry in the new initial phases, reconstructs 55 literal finite progressions, and checks 557,056 adjacent binary positions in actual products by three.
