# Two odd divisors of the same immediate successor

Let s be a positive divisor of an odd N and let t,u be odd integers at least three with tu dividing s+1. Put V=v₂(t+1), W=v₂(u+1), k=N/s and h=k(s+1)/(tu). The final quotient is even, so h>k>0. The exact identity is N−(h−k)=h(tu−1). For m≤min(V,W) the right-hand side is zero modulo 2^m because each of t and u is −1. Consequently N mod 2^m ≤ h−k. Further, t≥2^(V−1), u≥2^(W−1), and (h−k)tu < htu=N+k≤2N. Thus

    (N mod 2^m)·2^(V+W−2) < 2N.

If each individual valuation is at most M and V+W≥S, then min(V,W)≥S−M. Testing exactly m=S−M therefore suffices. The first contradictory S is 652 for A, 728 for B and 2279 for C. The resulting caps on the two-child sums are 651, 727, and 2278. For C the successful column is 772. The accompanying JSON gives all three residues and margins.

For the twenty-eight original symbolic rows, suppose the low prime q is the selected secondary of A or B and C has exactly one simple primary. If the two free simple primes both arise directly from s+1 at that C primary, their product divides s+1. The previous dyadic cap 2864 budgeted 1507 for a single C successor and at least 424 separately for the duplicated A/B secondary. Replacing both by the joint 2278 gives 3211, below 3329. Two consecutive C successors give 2971 using the previously established chain bound of 2038. One C successor and another fixed A/B descendant give at most 2930 because the latter costs at most 490. Each of these conclusions uses the separate symbolic word tests when the two occupied free slots leave every variable layer its designated slot and the actual low tips. An extra unrestricted variable high prime is a separate case.

The executable checks every odd N≤4001, every odd s≥3 dividing N, and every pair of odd integers 3≤t≤u with tu dividing s+1. It tests every common two-adic column even for nonprime or repeated control values. Run `node replay.cjs` to reproduce the exact bounds and controls.
