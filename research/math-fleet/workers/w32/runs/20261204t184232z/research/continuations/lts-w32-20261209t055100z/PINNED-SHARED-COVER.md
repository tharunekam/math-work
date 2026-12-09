# Pinned shared-square cover decoding (research only)

Let a be any pin in the same norm-congruent Gaussian model. Write Z_a for its full product, and for each opposing point b write k=N(a-b), e=q/gcd(q,k), h=k e/q, d=gcd(Z_a,Z_b). Partition the actual opposite points into classes C_(e,d) by the actual e and shared full product d. By SHARED-SQUARE.md, d divides h. Also d divides Z_a. Let P_(e,d) be the ACTUAL palette in each occupied class and H_e the maximum h over actual edges of that e at this pin; H_e<=4eT. One may instead use the smaller physical maximum distance bound H_e<=e max_b N(a-b)/q. Define the occupied divisors D_e.

1. Different e classes have disjoint labels by gcd decoding.
2. If a label is shared by two distinct d,f within an e class, its h is divisible by lcm(d,f). Hence the ACTUAL intersection satisfies
 |P_(e,d) intersect P_(e,f)| <= min(|P_(e,d)|,|P_(e,f)|,floor(H_e/lcm(d,f))).
 If lcm(d,f)>H_e, the palettes are disjoint. This does not say every permitted label is attained.
3. For each class the deficit |C|-|P| is at most half its ordered distinct equal-label pairs. Summing these ordered pairs over e for fixed d is bounded by the old shared-full energy E_a(d)<=M_a/d^2: both opposing points are rationally divisible by d, and class pairs are disjoint.
4. For any finite sets P_i, sum |P_i|-|union P_i| <= sum_{i<j}|P_i intersect P_j|, by counting each element of multiplicity r (r-1<=r(r-1)/2).

Thus the complete palette K, even at this single pin, obeys
 K >= n - (M_a/2) sum_{d in D} 1/d^2
           - sum_e sum_{d<f in D_e} min(|C_(e,d)|,|C_(e,f)|,floor(H_e/lcm(d,f))),
 where D is the union of the occupied d. This uses the earlier energy upper bound only on internal collisions, not on the cross-class collision pairs. For exact finite diagnostics, replace the first term by actual internal ordered collisions /2, or by the exact internal label deficit; replace the second by actual pairwise palette intersections (or exact cross-class union deficit).

Near-square-root budget T=n^(1/2+o(1)), prior M_a<=n^(1+o(1)) uniformly (Z_a<=T for nonzero points). If all actual d>=n^delta for some fixed delta>0, then sum_{d in D}1/d^2<=1/(ceil(n^delta)-1) and internal duplicate loss is o(n). If in addition the last displayed cover sum is o(n), then K>=(1-o(1))n, excluding the root gain. In particular this holds if the pairwise lcm threshold separates every occupied class of a fixed e. Without this hypothesis, a sublinear palette must realize n-o(n) actual cross-class union deficit at each such pin: most of the compression must come from labels genuinely shared between distinct shared-full products, not merely possible shared squares. A large upper-envelope overlap budget does not prove such sharing.

This is an additive loss/decode refinement of prior second-moment divisor overlap and shared-full energy bounds, not a general planar lower bound. It applies to both sides separately and any number of prime blocks. It also applies to a selected submask of the opposing points with the corresponding n and H_e. The near-square-root consequence is conditional, and the present finite constructions have much larger T, so no such asymptotic regime is claimed.

## Exact finite review
An independent replay uses expanded dot products, Gaussian split residue classification, exact full product and mismatch computation, and all actual mixed edges from both experiments. It evaluates every row on both sides. Per pin, n-|P| is exactly the sum of internal class label deficit and cross-class union deficit. The cross deficit is bounded by the actual pairwise intersection total, in turn bounded by the integer lcm cover cap; each observed shared label is explicitly checked divisible by that lcm. H_e is the actual maximum normalized label, not the larger radial envelope. This verifies the finite inequalities independently of the original search program. The receipt reports all counts, including the large difference between possible cover cap and actual sharing. No kernel verification or external review claimed.
