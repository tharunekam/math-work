# Joint replacement Hall constraints from actual maximum Ramsey order

2026-12-04. Written proof, with a graph-level Lean draft of the central selected-pair lemma. This is a new direction beyond fixed/adaptive row certificates: it uses joint feasibility of several rows, rather than attempting to infer certificate packing from their Hamming distances.

## 1. Full lifted graph and exact mixed-witness cover

Let C be a maximum-order (k,k)-avoider on V, N=R(k,k)-1. Delete E subset V, |E|=h. Suppose an avoiding extension on (V\\E) union W exists, with t=|W|<=h, preserving every old-old edge. The new-new graph and new-to-retained rows are arbitrary but jointly avoiding. Lift it to a graph J on V union W by restoring the old C and assigning EVERY edge between E and W arbitrarily. Neither the lifted graph itself nor its extension to the deleted vertices is assumed avoiding.

Every monochromatic K_k in J contains a vertex of E (else it lies in the avoiding extension) and a vertex of W (else it lies in C). Call such a clique a mixed witness. For each mixed witness K choose just ONE pair (e_K,w_K) in (K intersect E) x (K intersect W). The choice is arbitrary and may depend on all of J. Form the bipartite selected-pair relation A, with A(w)={e : (e,w) was selected for some K}.

**For every choice of lifted colors and every selection of one pair per witness, A has a matching saturating W.** This is stronger than Hall for the full witness-incidence relation. Proof: for T subset W, remove from V every vertex in A(T)=union_(w in T) A(w) and retain the new vertices T. The remaining graph has N-|A(T)|+|T| vertices. Any forbidden clique K therein would have its selected new endpoint in T and its selected old endpoint in A(T), contradiction. Thus it avoids both colors; maximum order forces

    |A(T)| >= |T|  for every T subset W.                   (44)

Hall's marriage theorem supplies an injection f:W->E with f(w) in A(w). Notice the proof uses maximum order, not local saturation. A forbidden clique can involve several new vertices; its selected pair need not correspond to a single-row witness.

## 2. Arbitrary prescribed near-pair relation and far-only witnesses

Let L subset E x W be ANY proposed admissible matching relation, for example (e,w) is in L when the new retained row is within radius d of e's original retained row. Denote its matching number by nu(L). Select the witness pair from L whenever K contains any pair in L; choose any pair otherwise. By (44) the selected relation A admits a matching of size t. At most nu(L) of its matching edges can lie in L, so at least t-nu(L) matching edges are outside L. Each such edge was selected from a witness containing NO pair in L. Distinct selected edges come from distinct witnesses (each witness chose only one pair). Thus there exist at least

    t-nu(L) distinct L-free mixed witnesses,
    with their selected old/new endpoints disjoint.       (45)

For the Hamming near relation, if F subset W consists of genuinely far rows (no near deleted anchor), the same matching assigns every w in F to a distinct deleted anchor through an L-free witness. This is a joint-feasibility constraint absent from the information argument, which could not bound disjoint certificate supports from Hamming distance alone. Pair-disjoint selected endpoints do NOT imply the full witness supports are pairwise disjoint.

All statements hold for every possible coloring of the previously unspecified E-W edges. In particular, any construction of a lift in which fewer than t-nu(L) L-free monochromatic witnesses survive would contradict the existence of the original jointly avoiding replacement. This gives a precise new target for a mixed-pin or randomized lifting estimate.

## 3. Full-support transversal condition and why it is not enough

For each T subset W consider J on V union T and the hypergraph of old-vertex supports of its mixed witnesses. Every old vertex hitting set of size less than |T| would leave an avoiding graph of order greater than N, impossible. Hence its transversal number is at least |T|. It is at most h because E is a hitting set. For a budget-filling replacement t=h, E is a minimum hitting set for the full witness family, so each e in E has a private witness whose old support intersects E in exactly {e}; otherwise E\\{e} would still hit all witnesses. This recovers a tight deletion certificate. Private witnesses may involve overlapping new vertices and retained old vertices, so private witnesses alone do not yield disjoint full supports.

The genuinely new remaining task is bounding L-free witnesses in a lift chosen using mixed-pin statistics, or finding a relation L with a sufficiently rigid near-match property. The present theorem supplies a lower bound, not the conflicting upper bound. It does not yield a separated-scale growth relation or determine the Ramsey limit. No claim of a complete parent result is made.

## Lean scope

JointWitnessHall.lean (draft) proves the exact pair-cover-to-matching implication for an actual two-color graph on the sum of old and new vertex types, using the checked finite Ramsey threshold and Mathlib's pinned finite Hall theorem. The hypotheses encode all forbidden cliques having a selected old-new pair; the preceding proof checks those hypotheses for any lifted jointly feasible replacement. The draft requires a fresh pinned compiler and axiom receipt. The preceding graph-specific CodebookGraph module now passed all three declaration audits in run 47394684625, and is promoted unchanged.

## 4. Transversal and disjoint restored-interface witness strengthening

Let delta=t-nu(L), and regard each L-free witness K as a hyperedge K intersect (E union W), discarding its retained old vertices. These nonempty supports have at most k vertices. Their transversal number is at least delta, for every lift. Indeed, suppose Z subset E union W hits all L-free witnesses. For each such witness select a pair incident to Z (possible since it meets both E and W), while from each other witness select an L-pair. Every matching edge outside L in the resulting relation is incident to Z; in a matching there are at most |Z| such edges. By (44) there are at least delta such edges, so |Z|>=delta.

In particular, after fixing ANY protected set Z, the subfamily of L-free witnesses disjoint from Z still has transversal number at least max(0,delta-|Z|), because adding Z to a cover of that subfamily covers the entire family. Hence that subfamily contains at least delta-|Z| distinct witnesses when this is positive. Furthermore, greedily select a maximal family with disjoint supports in E union W. Its union hits every witness in the subfamily and has size at most k times the family size. Therefore it has at least ceil((delta-|Z|)/k) members. Their unspecified E-W interface edge sets are pairwise disjoint. They may share retained old vertices, so this is NOT a disjoint-full-graph witness packing claim.

This is a graph-specific joint-feasibility invariant, unlike the unsuccessful Hamming-distance approach to packing single-row supports. It is weaker than the single-row disjointness needed in (42), but gives a concrete family of disjoint mixed witness variable sets.

## 5. Exact randomized-lift inequality, including trimming of overloaded endpoints

For any fixed original jointly avoiding replacement, all edges except those between E and W are prescribed. Choose independent random colors for the unspecified edges, with red probabilities p_{e,w} in [0,1] (no constant-bias assumption). For c in {red,blue}, define a candidate (D,B,S) where nonempty D subset E, nonempty B subset W, S subset V\\E, |D|+|B|+|S|=k, every prescribed edge in D union B union S has color c, and D x B contains no pair in L. The candidate forms an L-free monochromatic witness precisely when the |D||B| unspecified crossing edges all have color c. Define

    p_red(e,w)=p_{e,w},     p_blue(e,w)=1-p_{e,w}.

For every fixed Z subset E union W the following exact necessary inequality holds:

    sum_{c in {red,blue}}
      sum_{candidate (D,B,S) of color c : (D union B) intersect Z = empty}
        prod_{e in D, w in B} p_c(e,w)
        >= max(0, t-nu(L)-|Z|).                           (46)

This is the expectation of the count in section 4, which has the stated lower bound in EVERY lift. No probabilistic independence between overlapping witness events is assumed; the product is only for the distinct edges inside one candidate. This improves a bare union-bound obstruction in two specific ways: the right side is the matching deficit, rather than one, and arbitrary highly loaded endpoints can be removed from the census at a cost of at most one per endpoint. The independent-color hypothesis can even be dropped by replacing each product with the exact joint probability of that candidate's crossing edges.

For a fixed size pair i=|D|, j=|B| and constant p, this recovers a color-resolved sum with factors p^(ij) and (1-p)^(ij), but the new lower bound applies to each trimmed census. This does not by itself supply a conflicting upper bound. In particular the i=j=1 contribution may dominate; one must control it for genuinely far retained rows using new joint-feasibility structure, not recycle the earlier failed unconditioned splice estimates. The precise next target is an upper bound for some choice of L, Z and p_{e,w} whose sum in (46) is strictly below delta-|Z|, or a direct structural contradiction from the disjoint restored-interface witnesses. No such upper bound is established yet.

## Verification follow-up

Pinned run 47395346248 passed JointWitnessHall with one audit and all 53 audits across twelve modules. Zero errors or warnings, no unapproved axioms; source SHA-256 `92309afb3242c180051b3128fd89b4f11257653fdf888d2be7c03b36abade555`. The checked source is promoted unchanged. The written application (45), transversal strengthening and expectation (46) are not claimed to be separately Lean formalized.
