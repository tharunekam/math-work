# Projection with monotone shared residual noise

Status: complete written conditional supporting theorem, no pinned Lean verification, no proof of the prize root. Builds on PrivateEdgeNoiseDescent.md, committed as 9da6725d507c9eb73d98fe3a29b31ae412003e23. It permits genuinely shared residual coordinates, unlike the pairwise-disjoint residual condition.

## Criterion

Use the setup of the preceding projection theorem: an edge Boolean value B_e supported on T_e union R_e, with T_e=S_u union S_v contained in J and R_e contained in the complementary coordinate set L. Each support is countable. For a possible four-clique Q, define

    W_Q = {i in L : i lies in R_e for at least two edges e of Q},
    D_e = R_e minus W_Q.

The D_e for the six edges of Q are pairwise disjoint. Allow W_Q to be arbitrarily large (it is countable). Suppose that for each Q there is a common orientation of the coordinates in W_Q, i.e. independently exchange 0 and 1 at some of them, with the following property:

* For random forcing, the six B_e have measurable representatives on T_e union R_e whose indicators are increasing in W_Q intersect R_e, holding all other coordinates fixed. The representatives and the common orientation may depend on Q.
* For Cohen forcing, the corresponding regular open representatives on their coordinate supports are increasing in W_Q intersect R_e in that same orientation.

There is no monotonicity requirement on private coordinates D_e, and no requirement on vertex coordinates. These are sufficient hypotheses, not necessary conditions. In the disjoint-residual case W_Q is empty and the hypotheses are vacuous.

**Theorem.** Under the appropriate hypothesis, the projections A_e onto T_e defined in PrivateEdgeNoiseDescent.md have zero sixfold meet for every quartet, hence the projected graph H is forced K4-free and countably edge-Ramsey below the projected condition. All the ground-witness corollaries of that theorem apply. In particular shared residual noise with clique-wise common signs does not create a new source of four-clique exclusion after vertex supports have been projected out.

## Random forcing

Fix Q and abbreviate W=W_Q and T=union of the four vertex supports. Since the orientation is common, flip the coordinates in W where necessary. Product fair-coin measure is invariant under these flips. For fixed base assignment x on T and shared assignment z on W, put

    g_e(x,z) = integral_{2^{D_e}} 1_{B_e}(x,z,y) d mu_{D_e}(y).

The function depends on z only through W intersect R_e and is increasing in the usual product order on 2^W. It takes values in [0,1]. Its integral in z is precisely the conditional marginal f_e(x) used to define A_e. Integrating over the disjoint private blocks first gives

    mu(intersection_e B_e)
      = integral_{2^T} (integral_{2^W} product_e g_e(x,z) d mu_W(z)) d mu_T(x).

For completeness, the positive-association inequality needed here is elementary. For increasing functions f,g:[0,1]-valued on n fair bits, induction on n proves E(fg) >= E(f) E(g). Conditional on the last bit b, apply the inductive inequality to f_b,g_b. The two conditional means of f and those of g are nondecreasing in b. For two pairs of reals a_0<=a_1 and b_0<=b_1,

    (a_0 b_0 + a_1 b_1)/2
      - ((a_0+a_1)/2)((b_0+b_1)/2)
      = (a_1-a_0)(b_1-b_0)/4 >= 0.

This gives the induction, starting with constant functions. A product of nonnegative increasing functions is increasing, so repeated application gives the finite-family inequality E(product f_i) >= product E(f_i).

The same inequality holds for measurable increasing [0,1]-valued functions on countably many fair bits. Choose finite initial coordinate sets increasing to the support. Average each function over the remaining bits; the resulting function on the finite coordinates is still increasing, bounded by one, and has unchanged expectation. These averages converge in L1 to the original function by cylinder approximation (or the conditional-expectation contraction argument in RandomLocalDescent.md, first for finite-coordinate approximants). For six such functions the absolute difference of the products is bounded by the sum of the six absolute differences, by telescoping and the unit bounds. Passing to the limit yields the countable-product inequality. This also covers finite or empty W.

Apply it at each x to the six g_e(x,-). Thus

    mu(intersection_e B_e) >= integral_{2^T} product_e f_e(x) d mu_T(x).

The left side is zero by forced K4 exclusion. The right side is nonnegative, and is strictly positive if the set where every f_e(x)>0 has positive measure. Therefore the meet of the six A_e is zero. The measure-theoretic representatives may differ with Q: replacing any one by an equivalent representative changes its conditional marginal only on a null set, so A_e is the same Boolean value.

## Cohen forcing

Fix Q and its common orientation on W. The projection A_e is the join of restrictions to T_e of finite conditions whose cylinders are contained in the regular open B_e. As in the preceding proof, if the six A_e have nonzero meet, choose a finite base t on T below that meet and successively strengthen it by projected decisions s_e restricted to T_e until a common t* is obtained.

For each chosen finite deciding assignment s_e, erase every assignment on W intersect R_e whose bit is the lower value in the common orientation. The resulting weaker assignment still forces B_e. Indeed any point of its cylinder on T_e union R_e can be changed at the erased coordinates to their lower values, obtaining a point in the original cylinder; that point belongs to the regular open B_e. Holding all other coordinates fixed and increasing in the erased coordinates returns to the original point, which therefore also belongs to B_e. Thus the whole enlarged cylinder is contained in B_e.

The remaining shared-coordinate assignments in the six conditions now always request the upper value in the same orientation. They cannot conflict. The private-coordinate assignments cannot conflict because the D_e are pairwise disjoint. Neither kind intersects T. Taking their union together with t* gives a common finite extension of the six weakened deciding assignments. It forces p and all six edges, a contradiction. The projected graph therefore is K4-free.

## Ramsey transfer and scope

The proof of transfer in PrivateEdgeNoiseDescent.md applies without modification, since the same B_e <= A_e and the same zero-sixfold-meet conclusions have been proved. The projected condition pi_J(p) forces H countably edge-Ramsey. The earlier Cohen vertex-local extraction applies directly, and the random vertex-local extraction applies under coherent/synchronized finite exhaustions. When needed, add the countable support of pi_J(p) as a fixed common root to the vertex supports (CoherentRandomSupports.md explains how to preserve coherent ranks when doing so).

The obstruction in the preceding note, using one bit to force opposite edges in opposite states, violates this common-orientation condition. In fact the new theorem implies the following more general necessary test: for any quartet whose six projected edges have positive meet but whose six original edges have zero meet, no clique-wise common orientation can make all the shared-noise sections increasing. This is a test of a proposed forcing construction; it does not exclude nonmonotone noise or more general graph names, and is consistent with Shelah's positive relative consistency theorem.

No actual forced countably Ramsey graph name meeting these conditions has been supplied. The ZFC root remains open. This proof uses ordinary finite induction, product measure and forcing Boolean algebra; it is not formalized in Lean. Do not interpret the recovered supplemental word-core transcripts or the numerical pilots as verification of this theorem.

Base branch at authoring: 86fac9c4c1808268219c0ad079be04ef3d468a4f. Concurrent finite numerical proof work remains untouched.
