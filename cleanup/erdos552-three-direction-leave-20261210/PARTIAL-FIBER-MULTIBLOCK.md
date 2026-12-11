# Multiple partial-fiber order blocks from a cyclic base

Same generation-28 forbidden-order support; extension of PARTIAL-FIBER-INTERVAL.md, preserving W9061569/W103 ownership and classical affine polarity attribution.

**Theorem.** Let Q be an odd prime power, k=2t>=2, and 0<=s<=t with l=k+2+2s<=Q. Every integer order N in [(l-1)Q,lQ] is realized by a simple k-regular C4-free graph. For Q even, every even order in that interval is realized.

Take cyclic base labels indexed by 0,...,l-1, with an edge exactly when cyclic distance exceeds s. Its degree is l-1-2s=k+1. Define a base perfect matching:
- pair 0 with m=s+1+t;
- pair s+1+j with s+1+j+t+1 for 0<=j<t;
- pair j with l-(s+1-j) for 1<=j<=s.

These disjoint pairs partition the labels. Their cyclic distances are respectively l/2=t+s+1, t+1, and s+1; each exceeds s. The first pair meets 0, the second family pairs all other neighbors of 0 among themselves, and the third family pairs the nonneighbors of 0 among themselves. Assign distinct field labels as follows: 0 is assigned 0, the t pairs of the second family are assigned t distinct two-element orbits of the nonzero involution a->lambda/a as in PARTIAL-FIBER-INTERVAL.md, and assign arbitrary distinct unused nonzero field labels to m and the 2s nonneighbors. There are enough orbits because k+2<=l<=Q, with l even, and enough unused labels because l<=Q.

Lift the base graph by the same dual-coordinate polarity relation. In the zero fiber retain S of size r=N-(l-1)Q invariant under y->-lambda-y. All other fibers remain full. For every lifted vertex whose base label is adjacent to 0, its degree is k if -x is outside S and k+1 otherwise. For retained zero vertices and vertices over nonneighbors of 0 its degree is k+1. The first two families of the base matching induce the same matching on surplus vertices as in PARTIAL-FIBER-INTERVAL.md. Each pair of nonneighbors induces an entire fiber-to-fiber perfect matching, since neither has a deleted neighbor. The union is a perfect matching on the surplus vertices; deleting it gives degree k everywhere. C4-freeness follows from the dual-coordinate lift and heredity. The odd/even possible sizes of S are exactly as previously proved.

## Roughly half of the registered two-square band is attainable

For every fixed c>=2, choose any sufficiently large odd prime power Q and k=Q-2c-1 (even), with k>=c^2 and k>=2. Both l=k+2 and l=k+4 satisfy the hypotheses. Write L=(k+c+1)^2 and U=(k+c+3)^2. The two disjoint integer blocks

    [L, (k+2)Q]       and       [(k+3)Q, (k+4)Q]

are in [L,U). Indeed L=(k+1)Q+c^2, Q>c^2, the second lower endpoint exceeds the first upper endpoint, and U-(k+4)Q=k+(c-1)^2+4>0. They have respectively Q-c^2+1 and Q+1 members, hence 2Q-c^2+2 total. The ratio to the full band size U-L=4k+4c+8 tends to 1/2 for each fixed c as Q tends to infinity. This does not fill the gap or disprove H2. It does rule out any universal claim that all orders in these two explicit blocks are forbidden at these shifted degrees.

The exact multiblock JavaScript audit constructed 794 graphs, from 53 cyclic bases, with 159522 lifted vertices, 634121 retained edges, 52861 repair edges, 5092537 common-neighbor wedges, and 3996 band checks. It independently constructs and checks every graph rather than relying on the proof's degree count. All assertions passed. The first audit separately covers s=0. The graph-level lift is previously kernel-accepted; full matching assembly and cyclic base cardinality remain written mathematics awaiting formalization and independent review.
