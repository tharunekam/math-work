# A resource bound on a mass-two side and the six-mark exceptional atom

Consider a finite positive stationary counterexample. If one side has mass at most two and its opposite has mass B≤9/2, put α=B−1. Then the first side has W>(33/3200)α. In the three-mark versus six-mark case the unique unmarked atom on the six-mark side has weight greater than 99/8200 and hence greater than 1/83.

Use the row gap F>33/100 and the monotone induced cover estimate of STATIONARY_RESOURCE_PERCENT.md. For the side being trimmed choose h=5α/8. If W≤(33/3200)α, the remaining mass a is greater than one: a≥1+(1/2−ε)/α by the original edge identity, and ε≤8W_hi/(5α)<1/2. Also a≤2. The loss and remaining excess satisfy

    ε≤8W_hi/(5α),   T′≤8W_lo/(3α),   E′≤5W_lo/3.

Now (1+W′_opp/a)(1+1/a)≤75/32 on 1≤a≤2. It is enough to set B=9/2 in the upper bound W′_opp/a≤B(a−1)²/(4a). The resulting function is (9a−1−1/a+9/a²)/8, whose second derivative is (54−2a)/(8a⁴)>0. Its endpoint values are 2 and 75/32. Thus the row error is at most (75/4)ε+3T′+4E′. Using the three disjoint allocations this bounds F above by

    (30/α)W_hi+(8/α+20/3)W_lo ≤ (32/α)W,

because α≤7/2. This contradicts F>33/100 under the asserted small-W assumption.

For the six-mark conclusion, SIX_MARK_SMALL_TWO.md gives mass at most two and FIVE_SIX_MARK_CAPS.md gives opposite mass strictly below 53/12. All seven nonzero small-side labels occur and exactly one is unmarked, say of weight p. Every marked outgoing degree is at most one at the limit. Hence W=p e(α−e), where e is the unique unmarked excess. As e(α−e)≤α²/4 and α<41/12, the preceding strict lower bound gives p>(4·33/3200)(12/41)=99/8200>1/83. It also gives e>33/(3200p) and α−e>33/(3200p), so the exceptional outgoing degree stays away from both endpoints.

Run `node verify_six_mark_excess_atom.mjs` beside the preceding SCC resource certificates. The executable pins and reruns the prior proof chain and checks the endpoint and atom constants in integer arithmetic.
