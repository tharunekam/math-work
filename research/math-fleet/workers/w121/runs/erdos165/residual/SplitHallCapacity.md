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
