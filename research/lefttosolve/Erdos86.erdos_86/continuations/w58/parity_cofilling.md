# Weighted square-parity cofilling and exact coordinate support of orbit changes

Written mathematics and finite integer replay, not a kernel certificate. This addresses a parity-changing move complementary to the full-switch orbit, not the unrestricted density target.

## Weighted alignment theorem

Let A,B be arbitrary binary edge labellings of Q_n, n>=2 (they may be square-free). Write h=A XOR B. For each unordered direction pair i,j let D_ij count the geometric ij-squares on which A and B have different edge parity; put W=2^(n-1). Give edits in direction i a nonnegative weight w_i. The distance to B's switching orbit is

    d_w(A,[B]) = min_g sum_i w_i |{i-edges xy : h(xy)+g(x)+g(y)=1 mod 2}|.

For an ordering pi, and later axes J_i={j: i precedes j in pi}, one has

    d_w(A,[B]) <= sum_i w_i min(W/2, sum_{j in J_i} D_ij).          (1)

In particular d_w <= sum_{i<j} min(w_i,w_j) D_ij, by sorting axes in nondecreasing w. The constant one on this last bound cannot be lowered, even when both input labellings are square-free.

Proof. Pick a uniform root r and integrate h along the increasing pi path from r to each x, defining g_r(x). For a fixed i-edge, the paths to its two endpoints share the prefix before i; the remainder is a strip of squares obtained by commuting i past each later j for which x_j differs from r_j. Thus the corrected bit on that edge is exactly the XOR of the h square parities of this strip. This follows by commuting two neighboring distinct flips and cancelling two occurrences of i. If the strip is empty the corrected bit is zero.

For each later j, average over the uniform root and the uniform undirected i-edge. The strip includes an ij-square iff the two j bits differ, with probability 1/2. Conditional on this event the geometric square is uniform among all W/2 ij-squares: each other coordinate is taken either from the uniformly independent root or from the uniformly independent low endpoint. The expected number of corrected i-edge bits equal to one is therefore at most sum_{j in J_i} D_ij, by the union bound on the strip (no independence of square bits is asserted). For each fixed root one may then add a linear vertex function to g_r, independently complementing any corrected row whose edit count exceeds W/2. This leaves the square syndrome invariant and makes the corrected i-row count min(d_i,W-d_i). Its expected value is at most both W/2 and E d_i. Summing weighted expectations yields (1) for at least one root and choice of linear phase.

The best right side of (1) has a finite exact subset recursion. For S a set of remaining axes, set F(empty)=0 and

    F(S)=min_{i in S} [ w_i min(W/2,sum_{j in S minus {i}} D_ij) + F(S minus {i}) ].

This is an upper certificate on the orbit distance, not the distance itself. It optimizes precisely the displayed order-dependent bound.

## Exact coordinate support of parity-pattern surgery

Let J be the graph on directions with edge ij iff D_ij>0. For any S, one can align A and some switch of B everywhere outside S (all edges in directions not in S) iff S is a vertex cover of J.

Necessity: a discrepant square with both directions outside S would have all four edge bits aligned. Sufficiency: take an order listing S first. For every i outside S all later pair discrepancies vanish, so the path strip proof gives zero corrected i-edge bits for every root, not just in expectation. Equivalently, independently integrate h on each face with S coordinates fixed. The additional linear phases can be applied only to S, ensuring no more than W/2 changed bits per changed row. Consequently the minimum number of rows needed, after any vertex switch, to change one parity pattern into the other is exactly the vertex cover number of J. The minimum weight of the allowed row support is its weighted vertex-cover number; and d_w <= (W/2) times that number. A modification of the original A to B's orbit is obtained by changing these corrected bits. It need not be square-free at intermediate or final stages: a switch of a square-free graph need not remain square-free. Thus this result supplies a geometric localization of parity-changing moves but does not establish monotone vacancy improvement.

## Lower certificates and sharpness

For any corrected representative, let d_i count its nonzero bits in row i. Every discrepant ij-face contains at least one corrected edge, and a fixed i- or j-edge lies on exactly one ij-face. Hence d_i+d_j>=D_ij for every pair. The corresponding weighted fractional covering LP gives a lower certificate, as does sum_i d_i >= (sum_{i<j}D_ij)/(n-1). These lower bounds need not determine d_w.

Sharp examples: take B empty and A with a single active row i, whose value is x_j. These are square-free, all ij-square parities are odd, all other square parities even; D_ij=W/2. Each discrepant square requires an edit, and no edge in the two directions serves two such squares. Thus d_w=(W/2)min(w_i,w_j). More generally take disjoint axis pairs (i,j) and one row i=x_j for each pair. The same square-incidence lower bounds on disjoint row pairs match (1) exactly (the resulting labelling need not be square-free when multiple pairs are active). This also proves sharpness of the capped vertex-cover estimate.

A contrasting diffuse example takes h_i(x)=sum_{j<i}x_j mod 2, giving all square parities odd. Every representative and its complement are square-free, all squares have one or three retained edges, and the signed-degree identity gives E[(2d/n-1)^2]=1/n. With unit weights, d_w/E >= 1/2-1/(2 sqrt(n)), while the capped bound is (n-1)/(2n). The interval tends to 1/2. Thus in a fully diffuse parity pattern an orbit change from the zero pattern can require changing asymptotically half of all ambient edges. A bounded number of row changes cannot capture that obstruction.

## Relevance and limitations

The discrepancy support is on pairs of directions, not on vertices of the host cube. The theorem identifies exactly when a target parity pattern is reachable by few row edits modulo switching, and gives two-sided weighted edit certificates. For an orbit with a known square-free optimum this is a way to quantify the distance to other patterns, but not a bound on feasible optima: the alignment gauge need not preserve square-freeness. The root CofinalSparseWitnesses remains open. Neither the padding trap nor this cofilling theorem controls unrestricted square-free near-extremizers.

Replay: node parity_cofilling_replay.js. The exact integer checks enumerate all binary cochains through Q3, sample arbitrary and actual square-free graph pairs in Q4/Q5, enumerate all roots and selected axis orders, verify the row-wise union bounds, capped bounds, cover gauges, incidence lower certificates and exact minimum over vertex switches in small cases. The dynamic programming bound is compared with complete order enumeration when available. The matching examples and all-odd signed-degree checks are independent controls.
