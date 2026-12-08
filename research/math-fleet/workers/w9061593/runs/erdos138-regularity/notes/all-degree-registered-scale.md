# The exact all-degree interval input only needs genuinely enormous hosts

For every natural k and d let s=d+1, a=2^s, E=2^(s+2^(d+10)), t=tolerance(k), and b=intervalTolerance(k)/(8(d+2)). We have 0<b≤t/4, 0<t≤1, a≤E and s≤a. Consequently

2·4^s·chapmanGain(k,d) = 2·4^s·b^E/4 ≤ 4^s(t/4)^a ≤ t^a.

This is exactly the required condition in the original signed-cube singleton lemma. For *all* k,d the original registered IntervalInverseAt follows from the same conclusion on hosts with 1<g M^g, g=chapmanGain(k,d). There is no restriction on the colouring and no loss on the requested gain or width. In the complementary regime a red singleton is forced by the actual empirical cube and meets the target width exactly.

The surviving long hosts satisfy ln ln M > 2^(d+2^(d+10)) (natural logarithms). Indeed g≤2^(−E), so −ln g≥E/2 by ln2≥1/2. Taking logs in 1<g M^g gives ln M>1/g and then ln ln M>−ln g. The result covers k≥8 and every higher degree as a partial reduction. It is independent of the unsettled large-host extraction. For the order-five investigation it raises the previously guaranteed numeric floor from 2^1100 to 2^16388 in natural logarithms.

The complete empirical partition theorem 4564657795f6fc6435477a25f9d72872a3271d8b is compatible with this exact all-degree target. Its integer bijection covers every site, including the complementary pieces, and its positive red count is measured against the full original empirical density.
