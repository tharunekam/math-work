# Partial-fiber deletion: consecutive attainable orders

Generation 28 of the existing forbidden-order support for W9061569/W103, building on the classical dual-coordinate affine polarity relation and the exact graph-level four_free theorem in DualPolarityLift.lean (run 48715096264). No root or H2 solution and no priority claim for the classical relation.

**Theorem.** For every odd prime power Q and even integer 2 <= k <= Q-3, every integer order N in [(k+1)Q,(k+2)Q] admits a simple k-regular C4-free graph. For even prime powers Q and even 2 <= k <= Q-2, the same holds at every even N in that interval.

Proof. Work in F of size Q. Choose lambda nonzero, nonsquare if Q is odd and 1 otherwise. The involution a -> lambda/a of F* has no fixed points in odd characteristic, one in characteristic two. Select k/2 of its two-element orbits (possible by the bounds), and a further nonzero label a0 outside them. Let A consist of these k labels, a0, and 0. Use the complete-base dual polarity graph on A x F, with different labels a,b joined exactly when x+y=ab. This graph is (k+1)-regular and C4-free by the preceding verified lift theorem.

For desired r=N-(k+1)Q, retain only coordinates S in the zero fiber and retain all other fibers. Choose S of cardinality r stable under the involution y -> -lambda-y. In odd characteristic this involution has exactly one fixed point and (Q-1)/2 two-cycles, so every r is possible. In characteristic two it has no fixed point and Q/2 two-cycles, so every even r is possible.

An outside vertex (a,x) loses exactly one neighbor if -x is not in S, and no neighbors otherwise. Every retained zero-fiber vertex keeps all k+1 neighbors. The vertices still of degree k+1 are precisely the retained zero fiber and the outside vertices with -x in S.

Delete the following matching:
* Match (0,y) to (a0,-y) for every y in S.
* For each selected unordered pair {a,b} with ab=lambda, match (a,x) to (b,lambda-x) whenever -x is in S.

The second edge exists in the induced graph, and its other endpoint is also of degree k+1 because -(lambda-x)=-lambda-(-x) lies in S. The matching covers precisely every vertex of degree k+1 once, since the label pairs are disjoint and the maps are involutions/bijections. No vertex of degree k is touched. Deleting it gives the claimed regular graph; deleting vertices and edges preserves C4-freeness. This includes r=0 and r=Q.

## Registered band consequence

Fix any c>=0. For each sufficiently large odd prime power Q let k=Q-2c-3 (even). If k>=max(2,c^2), then every one of the Q+1 consecutive orders above lies in the actual H2 band [(k+c+1)^2,(k+c+3)^2). Indeed
  (k+1)Q - (k+c+1)^2 = 2k-c^2+2 >= 0,
  (k+c+3)^2 - (k+2)Q = k+c^2+2c+3 > 0.
Thus at the shifted degrees associated with every sufficiently large odd prime power, a contiguous block of roughly one quarter of the entire two-square band is attainable, rather than just eight isolated orders. For even Q choose k=Q-2c-4; the upper difference is (c+1)^2>0, and the lower difference is 3k-c^2+3>=0. This gives Q/2+1 even orders in the band. These are attainable orders, not a proof of an unrestricted forbidden order, nor a disproof of H2.

## Verification and limits

The actual exact JavaScript regression constructed 747 graphs over eight odd prime fields and three binary fields, checked 142413 vertex degrees, 827494 retained edges, 37281 matching edges, 10561046 common-neighbor wedges, and 4004 band endpoint inequalities. All assertions passed. The prime 3 has no nontrivial k in the asserted range. See partial_fiber_audit.mjs. The finite replay is not a proof of the unbounded theorem; the preceding argument supplies it. The separate Lean source proves scalar repair closure and band endpoint lemmas only, not the full matching assembly or field orbit cardinality. Independent owner review is required.
