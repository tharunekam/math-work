# Frequent pinned distances after deleting shallow vertices

Let A contain n≥3 planar sites, with R rare distances. Write H(o) for the number of globally frequent distances seen at the prescribed o∈A (every count uses the original n). Suppose deleting t other sites makes o a vertex of the convex hull of the retained set Q. Put K=R+2 and k=R+H(o)+1. Then either

    n ≤ 2+2(R+1)²

or

    n+2 ≤ 4t(t+1)+4(4R+5)(R+2)(R+H(o)+1).

For t=o(√n), bounded R therefore forces H(o) to grow linearly. More generally t≤θ√n with fixed θ<1/2 yields an asymptotic lower coefficient (1−4θ²)/[4(4R+5)(R+2)] up to a vanishing error for fixed R.

**Supporting lens.** For the retained finite set, o∉conv(Q∖{o}) makes it strictly exposed: the latter hull is closed and convex, so a continuous linear functional strictly separates it from o. Write the inward normal as w. For every z≠o in Q, choose s large enough that |z−o|²≤2s⟨w,z−o⟩. A common s works since Q is finite. Increase s until |o−z|≤s|w| for all z. Then b=o+s w gives both |z−b|≤|o−b| and |z−o|≤|o−b|. The one-centre pencil for o covers Q, using T={0}∪rareDistances(A)∪pinnedFrequent(A,o), hence at most k radii.

**Common support.** If A has fewer than K distinct distances, two independent pins yield n−2≤2(K−1)² (canonical R2). Otherwise among the largest K distinct distances of A choose two distinct frequent values d and e. Each is still in the top K on Q if it occurs there. For either value, any edge avoiding both deleted sites and o has both endpoints in the common set B consisting of the first and last K sites in angular order in each nonzero radius shell of Q at o. Indeed chords strictly increase away from the other endpoint’s angular direction, and at most K−1 distinct longer lengths occur in A. The angular key is injective within a radius shell, so |B|≤2kK. On any subset B⊆A the upper rank of each of d,e is at most K−1, even when a length disappears. The canonical upper-rank multiplicity bound gives at most (4K−3)|B| edges at either length inside B.

**The remaining edges.** They meet a set W of c≤t+1 centres, consisting of the removed points and o. Take two circles about each centre, of radii d and e. Assign each unordered edge at either length touching W to the incidence at its other endpoint with one of these circles. This assignment is injective: the circle determines the chosen centre and radius, and the incident site determines the other endpoint. At any site on m circles the incidence count satisfies m≤1+binom(m,2). Distinct circles at one centre are disjoint. For each unordered pair of distinct centres there are four pairs of radii, each involving at most two common sites. Thus at most n+8 binom(c,2)=n+4c(c−1) incidences are available. Adding the two rows supported on B gives

    2n+2 ≤ n+4c(c−1)+2(4K−3)|B|,

and hence the stated bound. The two special radii need not be pinned at o, or be represented inside B.

**Many shallow sites.** When n>(4R+1)² for fixed R and the small-spectrum case has been excluded, the canonical peeling lemma at depth R+1 forces more than n/(4R+1) sites into these first layers; otherwise it would imply R+1≤R. Fix θ<1/2. Take layers up to and including the first layer for which cumulative size reaches θ√n. Every site in these layers was exposed after deletion of fewer than θ√n sites. At least θ√n sites consequently each pin a linear number of distinct globally frequent lengths under the same bounded-R hypothesis.

The independent linear-in-t estimate is proved conventionally in upper-rank-centre-incidences.md and dominates this quadratic cost for larger deleted sets.

Inputs: canonical R2 `card_sub_two_le_two_mul_sq`, `pairMultiplicity_le_of_upper_rank`, `rare_ge_of_small_peel`; evidence `PinnedPencils.Linear.supporting_lens`, `endpoint_of_noncentral`, and the finite two-centre-circle intersection theorem. This file gives a conventional argument; it does not assert kernel acceptance for the deletion estimate.
