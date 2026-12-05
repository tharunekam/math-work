# Capacitated Hall obstruction for signed splitting of a reference maximum set

Generation 14, exact Erdős 165 research line. This is a finite structural obstruction, not an explicit asymptotic equivalent or a claim of literature novelty.

## Exact signed Hall profile

Use the signed partial split construction from SignedPartialSplitting.md. Let H be triangle-free, S a maximum independent set of size a, X a subset of S and Y disjoint from S. Delete Y, split X into adjacent pairs, and choose one forbidden label independently on every surviving incidence x-u with x in X and u outside S. Old vertices retain the old edges. Write F_t for the split graph. For an independent U in H-(S union Y), put

    A(U) = {s in S-X : N(s) intersects U},
    B_t(U) = {x in X : U meets BOTH sign classes of N(x)},
    d(U) = |U| - |A(U)|    (signed integer).

The exact rank identity is

    alpha(F_t) = a + max_U (d(U) - |B_t(U)|).          (1)

Indeed, fixing the ordinary outside part U of an independent set, an unsplit reference vertex is usable exactly when not in A(U), and a split reference fiber is usable exactly when not in B_t(U). A fiber can contribute at most one vertex. Because S is independent, the usable choices in distinct reference fibers have no edges between them. Thus all usable fibers can be occupied simultaneously, giving |U|+a-|A(U)|-|B_t(U)|. Maximize over U, including the empty set. In particular F_t has rank exactly a if and only if |B_t(U)| >= d(U) for every independent U. The old Hall inequality only says |N(U) intersect S| >= |U|; the new condition requires many split incidences to be mixed under a single consistent signing. This is a deletion-critical / extremal strategy, independent of occupancy ratios.

## An explicit capacitated matching certificate

Choose thresholds h_x >= 2 for x in X, and c_x = 2^(h_x-1). For U with d(U)>0, let

    E(U) = {x in X : |N(x) intersect U| >= h_x}.

Suppose there is an assignment that sends each such U to d(U) DISTINCT members of E(U), with each x used at most c_x times in total. Then a signing with alpha(F_t)=a exists.

Proof: for a fixed x consider the traces N(x) intersect U assigned to x. Discard duplicates; at most c_x distinct traces remain, each of size at least h_x. Let D be the number of surviving neighbors of x. If no trace is assigned, choose any signing. Otherwise D>=h_x>=2. On its 2^D colorings, a trace T is monochromatic on 2^(D+1-|T|) colorings, including both constant colorings. On the nonconstant colorings the union of the bad events has size at most

    c_x (2^(D+1-h_x)-2) = 2^D - 2^h_x < 2^D-2.

Hence some coloring makes every assigned trace mixed. Choose independently at each x. For each U the d(U) distinct assigned fibers are now mixed; (1) gives alpha(F_t)=a. This proof handles overlap of traces without assuming any independence of the bad events. A weaker ordinary union bound would lose the equality case of the capacities.

The assignment is an integral max-flow problem with source-to-U capacity d(U), eligible U-to-x arcs of capacity one, and x-to-sink capacity c_x. Equivalently, by max-flow min-cut, a feasible assignment exists exactly when for every subfamily L of the positive-demand U,

    sum_{U in L} d(U) <= sum_{x in X} min(c_x, |{U in L : x in E(U)}|).      (2)

To see this cut formula, fix the set L of U-nodes on the source side of a cut. Each x can independently be put on the source side at cost c_x, or on the sink side at cost |{U in L : x in E(U)}|. The contribution of U not in L is their total demand. Minimizing gives (2). Integer capacities give an integral flow with distinct x for each U.

Now put M(a)=R(3,a+1)-1 and s=M(a)-|H|. If |X|>|Y|+s, then |F_t|>M(a), so every signing has rank greater than a. The certificate must fail. Thus for EVERY choice of h_x>=2 there is a subfamily L violating (2). In a rank-extremal graph (s=0), this holds for every independent reference split X and deletion Y outside S with |X|>|Y|. In particular, if no U has an individual eligible-incidence shortfall d(U)>|E(U)|, then a joint capacitated Hall failure is necessary. The profile also explains the singleton obstruction: if an outside vertex u has its entire nonempty reference support contained in X and survives Y, then U={u} has d=1 and no eligible x, and no signing can preserve rank.

This is a sufficient certificate for a good signing, not a necessary one: failing the capacity test does not imply every signing increases rank in a nonextremal graph. To resolve the Ramsey root it would still be necessary to derive feasible capacity assignments (or exploit the other parity obstruction) in the hypothesized deletion-critical counterexamples. No contradiction with the known lower-bound graphs is established.

## Verification scope

The independent finite audit compares actual split-graph vertex-deletion rank to explicit enumeration of old outside independent sets using (1). It separately compares augmenting-path maximum flow with explicit cuts over X, recovers a violating subfamily when flow fails, and checks that each feasible positive-demand certificate really has a safe signing. It covers all labelled triangle-free graphs through five vertices and all maximum reference sets, nonempty X subsets and Y outside S. The audit includes 282 feasible positive-demand instances; no case with all individual eligibility tests passed but joint capacity failure was encountered. Small finite regressions do not prove any asymptotic result.

The companion Lean module proves the upper half of the signed rank profile via disjoint finset cardinalities and the resulting exact sufficient Hall condition, and forces a positive-demand deficit in an oversized split. It imports the previous pinned split construction. The full equality and capacitated assignment argument above are mathematical proofs; the finite flow and coloring-capacity theorem are not claimed as formalized until separately checked.

## Exact compression and a stronger bipartite pair certificate

For each positive-demand U write T_x(U)=N(x) intersect U and retain the constraint ( (T_x(U))_{x in X}, d(U) ). Equal trace vectors need only their largest demand. More generally a constraint P dominates Q if d(P)>=d(Q) and T_x(P) is a subset of T_x(Q) for every x. A mixed trace stays mixed after enlargement, so any signing meeting P meets Q. Delete dominated constraints, retaining one representative of each equality class. Every removed constraint is dominated by a retained one (finite transitive dominance). Thus the resulting antichain of constraints is exactly equivalent to the original Hall demands, not an approximation.

The max-flow certificate and the necessary violation (2) apply to the retained constraints alone, with their representative demands and eligibility. In particular the extremal Hall failure must survive this compression. Counts of many maximum sets sharing the same traces cannot by themselves prove a genuine obstruction.

There is also a stronger, exact alternative to the capacity certificate. For each x choose a simple graph J_x on the surviving neighbors of x. Require that each retained constraint P has at least d(P) distinct x for which J_x has an edge with both endpoints in T_x(P). A rank-preserving signing exists if and only if these quota constraints can be satisfied by BIPARTITE graphs J_x.

Proof: from a rank-preserving signing take J_x to be the complete bipartite graph between the two sign classes, or simply select one mixed pair from each of d(P) covered traces. Conversely, if the J_x are bipartite, independently two-color each J_x (including isolated neighbors). Every selected edge has opposite colors, hence each covered trace is mixed, and (1) gives rank a. This is equivalently a pair-selector formulation: choose d(P) distinct split fibers per retained constraint and one unordered pair of distinct trace neighbors in each. The union of the selected pairs at each x must be bipartite. Under the oversized condition, every such choice, if locally feasible, produces an odd cycle in at least one J_x. The result is independent of the number of all possible signings.

The capacitated Hall test is a sufficient, computationally simpler certificate, but its failure is not equivalent to failure of this exact pair test. Two ten-vertex triangle-free examples make this distinction even after dominance compression. The exact edge lists and independent-set enumerations are in the targeted audit:
- With reference S={0,1,4,7}, X={4}, Y empty, a=4, the undominated nonempty traces are {3,8}, {3,9}, {6,8,9}, all with demand one. All individual eligibility tests hold at h=2 but three constraints exceed capacity two. Coloring 3 and 6 on one side, 8 and 9 on the other satisfies every trace. The split rank is 4 for that signing.
- With S={2,5,6,8}, X={2}, Y empty, a=4, the undominated traces are {0,1}, {0,4}, {0,9}, {1,4,9}, all with demand one. Every individual eligibility test holds at h=2 but no signing is safe: the first three pairs force 1,4,9 all opposite to 0, so their triple is monochromatic. These are nonextremal examples, not new Ramsey lower bounds.

A next attack is to use deletion-critical expansion to find X,Y whose compressed quota constraints admit a bipartite pair selector, or to prove that the inevitable odd cycles impose a new global density/rank restriction. The current result does not establish that such an X,Y exists.

The added SplitHallAttainment.lean candidate constructs an independent set attaining the profile for each U and proves the finite rankLE iff Hall signing statement. Together the two research modules formalize the exact profile at the rank-bound level; the capacities, compression and pair-selector theorem remain mathematical arguments pending their own formalization. Both modules require the pinned compiler replay.
