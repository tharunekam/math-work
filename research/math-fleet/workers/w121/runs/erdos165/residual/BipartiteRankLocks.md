# Bipartite rank locks: two edge-disjoint maximum matchings and cut certificates

W121 generation 25, Erdős 165. Auxiliary deterministic mathematical theorem; not a solution of the root, a new Ramsey coefficient, or a literature-priority claim.

## Local two-matching obstruction

Let H have independence number a and deletion-cost lower bounds d(s): a deletion leaving rank at most a-s costs at least d(s). Let X be an independent split set, Y a disjoint exterior puncture, and F_c the edgewise cross-augmented split from CrossAugmentedSplitting.md. Let P ⊆ X, Q ⊆ V(H)−(X∪Y) be disjoint from Y, with Q independent; put K=P∪Q. Its induced graph B is bipartite with sides P,Q. Let m=ν(B), r=|P|+|Q|−m=α(H[K]), using König's theorem. Assume r<a and

    |N_H[K] ∪ Y| < d(r+1).

The rank-lock lemma supplies an independent J of size a-r in the complement of N_H[K]∪Y. For i=0,1 let B_i retain exactly the edges of B with forbidden split label i. Every independent local set in B_i lifts using label i on its split members, and can be adjoined to J, lifted with the same label on J∩X. All base crossing adjacencies between K and J are absent; the new copy-copy edges only join opposite labels. Thus

    α(F_c−Y) ≥ a-r+α(B_i) = a+m−ν(B_i).

In particular a safe signing must have ν(B_0)=ν(B_1)=m, so B has two edge-disjoint maximum matchings. This extends the induced matching theorem (each matching edge is indispensable) to arbitrary induced bipartite pools. It applies to every edgewise signing, not only coordinated signs. Even when K has more vertices than an induced matching and no induced matching of size m, the obstruction applies.

More generally take any local P,Q as above and any r<a with |N[K]∪Y|<d(r+1), without assuming α(K)=r. Every vertex cover C_i of B_i satisfies |C_i|≥|P|+|Q|−r: lift (P∪Q)−C_i and J. For A⊆P and D⊆Q one may use the cover (P−A)∪(Q−D) together with the left endpoints of the signed edges from A to D. Consequently, summing the two inequalities yields

    2(|A|+|D|−r) ≤ e_B(A,D).

This is a signed-cover proof without any matching theorem; if the left side is negative it is vacuous. In particular a single violating subrectangle certifies unsafety for all signings. The same argument with both covers supported in the rectangle shows that every such rectangle requires two covers each of size at least |A|+|D|−r.

## Exact uniform feasibility and capacity cuts

For r=α(K), the following are equivalent:
1. Some signing of B preserves the rank of both uniform layers (not necessarily the mixed-label augmented graph).
2. B has two edge-disjoint matchings of cardinality m.
3. B has a subgraph of maximum degree two with 2m edges.
4. For all A⊆P, D⊆Q, e_B(A,D) ≥ 2(|A|+|D|−r).

(1) and (2) are equivalent by König and by assigning the edges of the two matchings different signs, assigning remaining edges arbitrarily. For (2)⇒(3) take their union. For (3)⇒(2), components of a degree-at-most-two bipartite graph are paths, isolated vertices and even cycles. Alternate labels along each path or cycle. Even-edge components contribute equal numbers; odd-edge paths each contribute one excess of a freely chosen label. Since the total 2m is even, an even number of odd-edge paths occur, and half can favor each label. Each label class is a matching of size m. Finally the integral max-flow network with source-to-P and Q-to-sink capacities two and P-to-Q edge capacities one has a cut specified by A on the source side in P and Q−D on the source side in Q. Its capacity is 2|P−A|+e(A,D)+2|Q−D|. All cuts have capacity at least 2m exactly when (4) holds; integral max-flow gives (3).

For coordinated signs the analogous uniform feasibility criterion is two size-m matchings with disjoint right supports. Use the same argument with right capacity one. The exact equivalent Hall inequality is |N_B(A)|≥2(m−|P−A|) for every A⊆P: minimize the cut over the right source-side set, observing each right vertex adjacent to A contributes at least one and can contribute exactly one. The union has left degree at most two, right degree at most one and 2m edges. Its alternating decomposition balances the two label classes, and right support determines the exterior coloring. This criterion is local to the chosen block; it is not a global existence theorem. In particular |Q|≥2m is necessary in the coordinated case.

Mixed-label copies can defeat even the exact uniform test. Take H=C4 with X one bipartition. Both layers preserve rank two exactly when both signed edge sets contain perfect matchings, hence the signs alternate around the cycle. For either exterior vertex u, its two incident edges have opposite labels; choose both split copies avoiding u. Those two copies have opposite labels but share the other exterior neighbor v, so the augmentation does not join them. Together with u they form an independent triple. All other signings already violate a uniform layer. Thus this four-cycle has no safe edgewise augmented split although the two-matching and capacity tests pass. This example concerns local uniform feasibility, not the strict deletion-cost lock (here r=a).

## Strict deletion-cost example

On vertices 0,...,9 use the triangle-free graph with edges

    01 04 05 09 12 16 18 24 25 29 35 36 38 46 67 79.

Its rank is four and actual rank-lowering deletion costs are d(1)=3, d(2)=5, d(3)=8, d(4)=10 (direct enumeration of all independent sets and induced subsets gives these values). Choose X={1,3}, Y=empty, P=X, Q={5,8}. K induces the path 1-8-3-5, rank two, unique maximum matching and three edges. Its closed neighborhood is {0,1,2,3,5,6,8} of size seven, less than d(3)=8. Therefore the two-matching obstruction certifies unsafety for every edgewise signing. Equivalently, the rectangle A=P,D=Q violates 3≥2(2+2−2)=4. Its antineighborhood {4,7,9} has rank two. This instance has no induced two-edge matching crossing X, and the seven individual boundary edge closed-neighborhood sizes (in the listed edge order) are 8,8,8,6,6,7,5, none below d(2)=5. Thus the certificate is strictly stronger than all the earlier robust edge and induced-matching thresholds. Exhaustive direct subset enumeration of all 128 augmented graphs finds rank five in 78 cases and rank six in 50. The graph is finite, not rank-extremal.

## Scope

The new Lean candidate formalizes the local uniform extension and the signed-cover lower bound; matching/cut equivalences and graph examples above are mathematical proofs. The independent finite audit checks these equivalences and direct ranks. The argument is independent of occupancy, but does not prove that every genuine deletion-critical sequence has a low-cost deficient bipartite block, nor would such a block alone establish the sharp Ramsey upper bound. The root remains open.