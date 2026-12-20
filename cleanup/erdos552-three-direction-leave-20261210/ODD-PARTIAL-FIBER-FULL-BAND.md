# Odd-base partial fibers fill the remaining alternating intervals

Scoped forbidden-order support generation 29, preserving W9061569/W103 ownership, classical affine polarity attribution, and the preceding even-base construction. Input: PARTIAL-FIBER-INTERVAL.md and PARTIAL-FIBER-MULTIBLOCK.md. The exact H2 at c2916d664b34002e22fd87e2d4ecc9f7f6acee67 asks for missing orders at arbitrarily large even degrees, not at every large degree.

## Odd-base interval theorem
Let Q be an odd prime power, k=2t>=4, and 0<=s<=t-2. Put l=k+3+2s<=Q. Every integer N in [(l-1)Q,lQ] is the order of a k-regular simple C4-free graph.

On the cyclic index set 0,...,l-1 first take edges of cyclic distance >s+1. This has degree l-1-2(s+1)=k. Add the disjoint consecutive edges (1,2),(3,4),...,(l-2,l-1), which were absent (distance 1). The resulting base graph H has degree k at 0 and k+1 elsewhere.

The neighbors of 0 are exactly indices s+2,...,s+1+k. Pair their two consecutive halves by pairing s+2+j with s+2+j+t for 0<=j<t. Each cyclic distance is t>s+1, so all these pairs are H-edges. Pair the nonneighbors other than 0 by pairing j with l-(s+2-j) for 1<=j<=s+1. Their cyclic distance is s+2 (since l>=2(s+2)), so these are also H-edges. This matching covers every nonzero index, pairs neighbors of 0 with neighbors, and nonneighbors with nonneighbors.

Choose a nonsquare lambda in F_Q*. The involution a->lambda/a has (Q-1)/2 two-element orbits, at least t since k+3<=Q. Assign distinct such orbits to the t neighbor pairs of 0, giving each pair labels a,b with ab=lambda. Label 0 by 0 and all remaining indices by distinct unused nonzero field elements, possible since l<=Q.

Use the earlier dual-coordinate lift on these labels times F_Q, with adjacency exactly when the base indices are adjacent and x+y=ab. It is C4-free by the earlier graph-level proof (two distinct vertices over different labels have at most one common neighbor by subtraction, and distinct vertices over the same label have none). Retain S in the zero fiber of size r=N-(l-1)Q, invariant under y->-lambda-y. This involution has one fixed point and (Q-1)/2 pairs; every r between 0 and Q is possible.

All retained zero vertices keep degree k. Over a neighbor label a of 0 a vertex (a,x) has degree k+1 iff -x is in S, otherwise k. Over a nonneighbor label every vertex has degree k+1. For each matched neighbor-label pair a,b delete the edge joining (a,x) to (b,lambda-x) exactly when -x is in S. Its two endpoints are simultaneously surplus because -lambda+x is in S iff -x is. For each matched nonneighbor-label pair delete the entire lifted perfect matching between their full fibers. These disjoint edges cover all surplus vertices once and no others. The resulting induced-and-edge-deleted graph is k-regular, C4-free and has the required order.

## Consecutive orders up to Q squared
Combine the preceding odd-base theorem with PARTIAL-FIBER-MULTIBLOCK.md (even l=k+2+2s, 0<=s<=t). For odd prime power Q and even k>=4 with k+3<=Q<=2k-1, every integer l from k+2 to Q occurs: even l uses the earlier theorem, odd l has s=(l-k-3)/2<=t-2. The intervals [(l-1)Q,lQ] join exactly. Therefore **every integer order from (k+1)Q through Q^2 is attainable**.

## Complete registered two-square bands on a subsequence
For c>=2 fixed, take sufficiently large odd prime powers Q and k=Q-2c-1. Then k is even, k>=4, k+3<=Q<=2k-1 (e.g. k>=2c+2). The band's lower endpoint L=(k+c+1)^2 satisfies L-(k+1)Q=c^2>=0; its excluded upper endpoint U=(k+c+3)^2 satisfies U<=Q^2 since c+3<=2c+1. Hence **every integer N in [L,U) is attainable** at these unbounded even degrees. More generally, if k is even, k>=4 and an odd prime power Q satisfies
    k+c+3 <= Q <= min(2k-1, floor((k+c+1)^2/(k+1))),
then the same whole-band conclusion holds. In particular any H2 witness for fixed c>=2 and sufficiently large k must avoid all odd prime powers in the interval [k+c+3,k+2c+1]. This is a restriction on the possible missing-order degrees, NOT a disproof of H2: H2 only needs an unbounded subsequence with missing orders and our construction provides an unbounded subsequence without them.

## Verification and status
The exact JS graph regression constructs the base, induced graph, repair matching and final graph independently of the degree count. It checks all r for every qualifying k,s over primes 5,7,11,13,17,19,23, and tests the arithmetic inequalities separately. See odd_partial_fiber_audit.mjs and odd_partial_fiber_audit.json. The written argument covers arbitrary odd prime powers; finite graph replay covers prime fields only. Full odd-base matching and interval assembly have not yet been kernel checked. Independent owner review required before any official filing.
