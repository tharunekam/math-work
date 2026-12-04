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
