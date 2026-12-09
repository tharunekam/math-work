# Exact worst-pattern comparison for the four-role occupancy extension

Disjoint cleanup claim: 3256bf83125c49ac1141bde87c201360253b99f6. Pinned predecessor: [ForwardOccupancy.lean at 081bb7e8](https://github.com/tharunekam/math-work/blob/081bb7e8a0ea3fc46200f155772c2c1d2d48c5db/research/math-fleet/workers/w842/support/far-ratio-audit/ForwardOccupancy.lean), blob 3e08924790266bd22256ed92febdaca13b71b930. Native run 47994818747 passed compilation and fresh import; both reports for Erickson.Occupancy.step contain only propext, Classical.choice and Quot.sound. The existing weighted-sum extension at af831fc474270dd9790cda8d7a03ae292d1dbc37 is separately awaiting native run 48144520414. This packet changes neither predecessor nor pending job.

Original coloring ideas retain attribution to Stacey, Weidl, Ranđelović, @ordinarybob and the W842 contributors. This is a separate mathematical refinement of the sufficient occupancy monotonicity bound, not an additional graph coloring range.

## Sharp comparison

Fix nonnegative E, positive r, q >= E+r, n=q-E, N=n+1, M=6q+E. Write F(n,k)=n(n-1)...(n-k+1) with F(n,0)=1. An admissible list of four counts k_i has 0<=k_i<=r and sum k_i<=2r. (The argument also works for any finite list satisfying the same bounds.) All the falling products in the ratios are positive.

The numerator of an individual pattern is A(q)=prod_i F(n,k_i). Its exact adjacent ratio is prod_i N/(N-k_i), by cancellation. Define f(k)=N/(N-k). This is increasing in k. For a<=b in [0,r] and delta=min(a,r-b), transfer delta from a to b:
(N-a+delta)(N-b-delta)=(N-a)(N-b)+delta(a-b)-delta^2 <= (N-a)(N-b).
Thus this transfer does not decrease f(a)f(b). Whenever two entries are strictly between 0 and r, one becomes either 0 or r. After finitely many transfers at most one entry is intermediate. Because the total is at most 2r, the product is bounded above by f(r)^2 (if there is one full entry and one partial entry use f(partial)<=f(r); if there are no full entries use f(partial)<=f(r); two full entries require all others to be zero). Equality is attained by (r,r,0,0). This is an exact bound over the abstract admissible patterns, without an assumption that this extreme pattern has positive weight in the actual dense-event sum.

For D(q)=F(M,r)^3 the ratio D(q+1)/D(q) equals [prod_{j=1}^6 (M+j)/(M-r+j)]^3 by factorial cancellation, also when r<6. Consequently every admissible pattern satisfies A(q+1)D(q)<=A(q)D(q+1) if and only if the following exact inequality holds:
P(q)=(N-r)^2 prod_{j=1}^6 (M+j)^3 - N^2 prod_{j=1}^6 (M-r+j)^3 >= 0.
Necessity uses the abstract extreme pattern. For a fixed weighted sum of these patterns, sufficiency follows by multiplication by the nonnegative weights and summation. Positivity of D gives the interval telescope as in the existing sum extension. No assumption about variable weights is made.

## Uniform certificate

For a fixed E,r,Q, substitute q=Q+t. Both sides are products of twenty affine factors, with integer coefficients. If all 21 coefficients of P(Q+t) are nonnegative, the inequality holds for every integer t>=0, by direct evaluation. This yields a simple uniform certificate, not a finite sampling argument. The cutoff search uses the old sufficient slope as its initial upper bracket; nonnegative shifted coefficients stay nonnegative when shifted further by a nonnegative integer (binomial theorem). At the returned cutoff the verifier checks every coefficient and the constant against the direct product formula. The independently computed exact comparison at Q-1 is negative for all 214 rows below, so the displayed cutoffs are minimal for monotonicity of *all abstract patterns over the whole tail* for these E,r, not merely minimal among coefficient certificates.

For E=74 and r=1..214, the old hypotheses q>E+r and 3q>=740+9r give the baseline in replay.txt. All 214 uniform cutoffs improve; aggregate reduction in starting orders is 36,120. For example r=181 changes 790 to 510, and r=214 changes 889 to 561. The certificate applies to the existing 453m and middle-order calculations, but no new probability estimate at the lower orders is asserted. In particular this does not by itself improve the sufficient color ratio or claim any additional coverage.

Run python3 -I verify.py. The attached output was executed locally in Python, with arbitrary-precision integer arithmetic; no Lean kernel acceptance is claimed for this refinement. Independent review and owner integration remain required.
