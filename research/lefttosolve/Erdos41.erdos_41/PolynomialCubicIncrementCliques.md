# A polynomial-sized set of simultaneous cubic increments

Write L=35,202,141,973,725, s=17,769,884,893 and K=3963. Let a be any strictly increasing infinite B₃ row of nonnegative integers. For every start b and integer k≥0 the interval [b,b+L Kᵏ] contains 2ᵏ⁺¹ increasing ranks, including b, such that for all distinct selected x<y,

    a(y)−a(x) > (y−x)³.

In graph language these selected ranks form a clique for the strict forward-difference relation. For every N≥L one obtains more than (N/L)^(log 2/log 3963) ranks in [b,b+N], by taking the largest k with LKᵏ≤N.

The common-interval theorem at 881fc02f5be6831d13413a8b1ed0d96445c49172 yields a pair at k=0 (choose U=V=0), with the first rank b. At the induction step take t=Kᵏ⁺¹ and let each child width be H=LKᵏ. They fit because 2L≤3963s. The theorem gives the two rank windows [b,b+H] and [b+H+i,b+2H+i], with i>0: both lie inside the parent window and every pair crossing from left to right satisfies the strict inequality. Apply the induction hypothesis within each full child, preserving its initial endpoint. Concatenating the two lists doubles their total length and preserves every pair inequality, including all cross-pairs. The numerical scale is independent of the rank origin and the row.

CubicIncrementCliques.lean states the finite cardinality conclusion with List.Pairwise, membership of the exact prescribed first rank and support bounds. Pinned verification of this new descendant is pending. The original assertion concerning unbounded cubic prices remains open.
