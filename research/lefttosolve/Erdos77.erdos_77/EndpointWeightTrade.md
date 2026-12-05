# Endpoint-additive weights: exact separation and an actual Ramsey counterexample

Continuation of (104)-(105) of WeightedExchangeDual.md. Written mathematics and exact finite search; not the parent limit.

## 1. Exact restriction to endpoint costs (106)

Let P be the interface pair set of a residual two-color rectangle system, with endpoint set X=E disjoint union W. For H subset P, let d(H)_x count its pairs incident to x. Restrict weights to w_(e,w)=u_e+u_w with every u_x>0. Then the weight of H is exactly u dot d(H).

Let G be the inclusion-minimal red hitting sets which also avoid every blue rectangle, and K the remaining inclusion-minimal red hitting sets. Because weights are strictly positive, every global minimum red hitting set is inclusion-minimal. The full minimum-support gate of ExchangeCompression.md is zero exactly when all minimum red hitting sets belong to G.

An endpoint-additive profile achieving zero full minimum-support gate exists iff there is some H in G with

    conv{d(T): T in K} intersect (d(H) - R^X_nonnegative) = empty.     (106)

If K is empty the condition is vacuous. If G is empty it is impossible.

Proof: all minimum red hitting sets are good iff some good H costs strictly less than every bad T. The inequalities are u dot (d(T)-d(H))>0 for all T in K, along with u_x>0. Gordan's strict theorem of alternatives gives infeasibility iff there are nonnegative multipliers lambda_T, not all zero, with sum lambda_T(d(T)-d(H)) <= 0 coordinatewise (the additional unit-row multipliers absorb the difference; a nonzero certificate cannot consist solely of unit rows). Normalize the lambdas by their sum to get exactly the intersection condition. The reverse implication also follows by taking the dot product with a strictly positive u. This is an exact finite condition for the endpoint-additive restriction, not a theorem that all Ramsey residuals satisfy it.

In particular, a single bad minimal hitting set with degree vector equal to or componentwise smaller than each good candidate (the bad set may depend on the good one) rules out any such profile. If the domination is strict in at least one coordinate for every good candidate, no global minimum is good. With equality alone, a good minimum can still exist but a bad minimum necessarily exists too. This distinction matters because the minimum-support bound charges every blue rectangle contained in SOME global minimum.

## 2. A two-orientation failure in an actual maximum-order graph

Use the existing noncopy Paley17 construction from weighted_exchange_test.js. Original deletion E=[0,1,2,3,6,7,8,10,12,13,16], retained U=[4,5,9,11,14,15], replacement W=[2,4,5,8,9,11,12,13,14,15,16], retained identification U->T=[0,1,3,7,10,6]. Edges within each copy are quadratic-residue differences mod 17. The retained identification preserves all 15 pair colors (checked directly); each 17-vertex copy avoids every monochromatic 4-clique (all 2380 four-subsets checked). By the classical R(4,4)=18, this is the actual maximum-order replacement setting used in prior checkpoints. Here we examine the residual after restricting to old indices [2,0,10] and new indices [4,5,10,2] (labels [2,0,16] and [9,11,16,5]). It is a residual subinstance, not itself a maximum-order graph. Encode interface pairs by 11*old_index+new_index. The raw system has 24 distinct forbidden rectangles, including long rectangles, and the peeled inclusion-minimal system has 10.

Exhaustive enumeration of all 2^12 raw pair subsets in each orientation and 2^9 core pair subsets in each orientation produces exactly one good inclusion-minimal hitting set and 15 bad ones in each of these four cases.

Raw orientation c=0: good H={2,26,32,115}, bad T={24,26,10,115}. The change is a 2-by-2 alternating switch between old indices 0,2 and new indices 2,10. Both degree vectors (in the order [old2,old0,old10,new4,new5,new10,new2]) are [2,1,1,1,1,1,1]. Thus any additive endpoint weights tie these candidates, and at least one minimum is bad.

Raw orientation c=1: good H={4,24,27,10,112,114}, bad T={2,24,26,10,114}. Degrees are respectively [2,2,2,2,1,1,2] and [2,2,1,2,0,1,2]. Strict domination means every endpoint-additive minimum is bad in this orientation.

Peeled core orientation c=0 has the same equal-degree switch. Core orientation c=1: good H={10,112,114,27,24}, bad T={10,112,26,115,24}. Both degree vectors are [2,1,2,1,1,1,2]. This is another 2-by-2 alternating switch, between old indices 2,10 and new indices 4,5. Thus neither orientation can make the exact minimum-support gate zero, EVEN THOUGH the residual full system is satisfiable, and this remains true with or without the core reduction. It also precludes the stronger strict-exchange gate from being zero for any additive profile, since every bad minimum yields an incompressible opposite rectangle. This is not a claim that endpoint-additive weights are useless for upper bounds above zero.

These are certificates for all positive real endpoint weights, not a sampled-weight counterexample. For a genuinely pair-specific profile to make all minima good, it must break the raw c=0 switch in the strict direction w_2+w_32 < w_24+w_10 (in the integer pair encoding); for the core c=1 switch it must satisfy w_114+w_27 < w_26+w_115. Additive profiles make both differences identically zero.

## 3. Exact finite experiment and next direction

endpoint_weight_trade_test.js enumerates 3000 deterministic noncopy residual samples; the reduced nonempty satisfiable subset contains only eight cases, with 16 orientation tests. Five orientation tests admit a degree-domination certificate against every good minimal hitting set; one residual has certificates in both orientations. The raw and peeled systems for the explicit case are checked separately. The archived JSON contains the exact masks, degree vectors, and residual rectangles. The small satisfiable sample is not evidence of asymptotic frequency.

The obstruction rules out a universal endpoint-additive tightening of (104), a concrete candidate from the previous continuation. The natural next restriction is a pair-specific interaction score (for instance a retained-clique overlap cost) whose 2-by-2 discrete differences break such trades. To solve the parent problem one would still need a separated-scale bound on the endpoint support of surviving degree-trade/interaction obstructions. No such bound or convergence statement is asserted.

Seven prior sources (ThresholdCloning.Checkpoint2, CliqueDeletion, CommonNeighborhood, RamseyBounds.Checkpoint3, CoupledMoments, Support, ConditionedSelection) were fetched at 902ad0cb91dc95bc061a144511eb38160f6486de; SHA-256 recomputation matched STATE and the actual receipts were inspected. The new mathematical separation is independent of the previously verified helpers except for the hitting-set formulation. The source uses the same rectangle generator as the prior weighted tests. Independent subagents and local Lean are unavailable here; a separate hosted kernel draft is requested, not yet certified.
