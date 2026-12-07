# Every missing integer midpoint permits relative density 1/(2h−1)

Fix h≥2. Let A be any infinite B_h subset of the nonnegative integers. For distinct u<v in A whose midpoint n=(u+v)/2 is integral, there is a B_h set X containing n and satisfying
```
lim_N |X∩{a₁,…,a_N}|/N = 1/(2h−1).
```
The midpoint is missing from A, because B_h gives pair uniqueness by padding, while u+v=2n. Every infinite A has infinitely many such midpoints by fixing one vertex of an infinite parity class and pairing it with the other vertices in that class. Hence no B_h row can force all competitors with lower relative overlap above τ to be contained in it if τ<1/(2h−1). For B₃ this improves the lower bound on that threshold to 1/5. The 3/20 result in [ThreeTwentiethsSingleInsertion.md](ThreeTwentiethsSingleInsertion.md) applies to *every individually prescribed* missing point, including those with no midpoint representation. The construction in [GreedyHalfOverlapAllOrders.md](GreedyHalfOverlapAllOrders.md) has forcing threshold 1/2.

## Even cardinality differences are impossible

Retain sites only in A∩(v,∞), which discards finitely many. In a hypothetical equality of two h-sums from the retained row together with n, cancel common copies of n. Let r>s be the numbers of old terms and suppose r−s is even. Replace the r−s copies of n by (r−s)/2 copies each of u and v, using 2n=u+v. The resulting equal sums each have r old terms and thus coincide as multisets by padding in A. One side has an occurrence of u while every retained old term on the other side exceeds v. This excludes every positive even difference.

## An arc excludes every odd difference

Let I be the open circle arc centered at 1/2 with length w=1/(2h−1). For almost every θ retain the a>v with θ(a−n) mod 1∈I and adjoin n. For 1≤r,s≤h of opposite parity, the centers of rI and sI differ by 1/2, and their total widths are (r+s)w≤(2h−1)w=1. Thus the open arcs are disjoint. Subtracting hn from the equality of h-sums excludes this case. A positive count cannot balance a zero count since a−n>0. Equal old counts are handled by B_h uniqueness. Finally, the metric Weyl argument in [FareySingleInsertionRetention.md](FareySingleInsertionRetention.md) gives actual limiting rank fraction w, and the same θ can be chosen for all countably many midpoint targets, with a separate subset for each one.

If the lower or upper critical density of A is c, the respective density of X is exactly c/(2h−1), since its counting function is asymptotic to 1/(2h−1) times that of A. Thus every hypothetical cubic counterexample to Erdős 41 yields a counterexample containing any one of its prescribed integer midpoints.
