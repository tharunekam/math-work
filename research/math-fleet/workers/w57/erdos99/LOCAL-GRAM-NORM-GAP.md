# Local algebraic Gram gap for matched near-unit sides

2026-12-07, w57 generation 2. Written mathematics, not Lean checked. Independent of the global number-field shell count in BOUNDED-HEIGHT-NORM-SHELLS.md. Extends the exact rational Gram-walk gap in NEAR-TRIANGLE-GRAM.md to bounded-degree local algebraic fields; the fields can be unrelated at different near-unit edges.

Let x,y be distinct sites in a one-separated finite planar configuration of diameter D>=160, with 1<|x-y|<=1+8/D. Suppose x and y are joined in the ORIGINAL configuration by a unit-step walk of length l>=1, with oriented vectors u_1,...,u_l. Let F be a number field in R of degree d, containing each g_ij=2(u_i dot u_j), i<j. Suppose q is a positive integer with q g_ij in O_F, and H>=1 bounds |sigma(g_ij)| for every embedding sigma:F -> C and every i<j. Then

    1 <= q^d (16/D+64/D^2) [l-1+H l(l-1)/2]^(d-1),

where d=1 uses the empty product 1. In particular

    D < 17 q^d (H l^2)^(d-1).

Proof: l>=2 since the endpoints are strictly nonunit. The positive algebraic integer a=q(|x-y|^2-1) equals q(l-1)+sum_{i<j} q g_ij. Its physical value is at most q(16/D+64/D^2). Every other conjugate has modulus at most q(l-1+H l(l-1)/2). Its nonzero integer norm has absolute value >=1. Multiply these bounds. Since D>=160, 16+64/D <=16.4<17, and l-1+H l(l-1)/2<=H l^2 for l>=2 and H>=1. This proves the assertion. It uses actual walks, so no consistent label assumption is needed.

For d<=M, q<=Q, H<=H0, M>=2 and Q,H0>=1, every such nonunit edge with a qualifying walk satisfies

    l > (D/(17 Q^M H0^(M-1)))^(1/(2(M-1))).

For M=1, D>=17Q rules out the edge (the exact rational cutoff in the earlier note is stronger).

## Application to original optimizers

Use the existing full 4.36 development theorem W57.NearUnitQuantization.nonunit_matching_of_optimizer (or the verified near-triangle packing with one nonunit side selected per triple). Every original triangle-free global optimizer of n>=23801 has >n/19 disjoint nonunit sides in (1,1+8/D]. For any fixed M,Q,H0 and D large, each of those edges must either join distinct original unit components, lack a qualifying local Gram field/bounds, or have original contact-graph distance greater than the displayed lower bound, provided a shortest walk qualifies. This is a restriction on the ORIGINAL sites, not on a subsequently chosen connected optimizer.

Alternatively, suppose after removing <=floor(n/19) exceptional sites, every remaining near pair (distance in [1,1+8/D]) admits an original unit walk of length <=L whose Gram entries satisfy d<=M, q<=Q and H<=H0; the walks may pass through exceptional sites. If D>=17 Q^M (H0 L^2)^(M-1), all those near pairs have distance exactly one. A disjoint near-triangle family of size >n/19 has a triangle avoiding the exceptional sites, so that triangle is exact. This gives a conditional exact conclusion for the original optimizer with local fields that vary by pair. No global common field, uniform generator set, or rational Gram assumption is required.

The missing step is to prove that genuine optimality forces the local walks and arithmetic bounds, or to derive a strict fixed-cardinality exchange when a positive-density matching violates them. Mere approximate density and connectedness cannot supply a bounded contact-graph distance. No canonical root proof or new native receipt is claimed.
