# Independent review: blue-midpoint H4

**PASS for the ordinary equivalence, both finite-search algorithms, and the exact static Lean candidate. Kernel verification remains pending.** I reviewed the frozen sources without contributing to their construction, modifying them, or rerunning either multi-million-node search.

The exact target is `OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1.H4`, with parent blob `ff267fc434efa0f859a94a8fad21a4bc5b07cc99`. It assumes the midpoint 108 is blue and the first subsequent red point p is 117 or 118. It seeks a positive d<109 for which 217−2d and217−d are red, under the original red3/blue15 avoidance hypotheses on 0 through 216. This is one nested H4, not the complete Green14 theorem.

## Exact endpoint equivalence

The two 218-cell obstructions fix p and 217 red and every point from 108 through p−1 blue. Extending an original coloring by a red 217 proves the forward implication: a blue fifteen-term progression cannot end at 217, so it would already contradict the original hypothesis. A red triple either lies wholly below 217 or ends exactly there; the latter yields the required pair. Positive step and the endpoint bound give 1<=d<=108, so the Fin 109 bound and natural subtractions are valid.

Conversely, restrict an AP-free 218-cell coloring to 0 through 216 and apply H4. The resulting red pair together with the already red 217 is a forbidden red triple. Both directions preserve all assumptions, colors and endpoints; there is no claim that arbitrary first-red positions are covered. Endpoint.lean SHA256 is `81c2f81e76a2d4a37909fb1ab48f5070a6cad28dcf55bf147a5dd1a6df4308a2`.

## Search and independent replay

The producer's negative three-literal clauses forbid red triples, and its positive fifteen-literal clauses forbid blue progressions. Its loops enumerate all positive steps inside 0 through 217: 11772 red clauses and 1590 blue clauses. The initial constraints are exactly the two red endpoints and the blue interval, with 11/12 unit clauses. Unit propagation is sound; copied branch states cover both colors. Its all-blue completion shortcut is valid only once every positive clause already contains red.

The replay is materially independent: it forces blue using the three geometric completions of each red pair, and forces red or detects conflict by enumerating blue-progressions incident to a newly blue point. Its red-vector iteration is not invalidated by these blue assignments. Every unresolved node requires a valid unassigned split point, then checks both colors. Successful leaves must be contradictions; missing bytes, invalid assignments and unused suffixes reject. This is a sound finite exhaustive certificate structure.

I rehashed the existing streams and bound their recorded exits and counts; I did not execute the search or replay again:

| p | Split bytes | Conflict leaves | Maximum depth |
| --- | ---: | ---: | ---: |
|117|2420963|2420964|39|
|118|1639498|1639499|36|

These records support the ordinary finite obstruction, not a Lean acceptance claim.

## Static formal assembly

The 503398-byte candidate SHA256 is `701af16c1e8b11d6714bcb875174f8c555810b0ee3a4ce376eda0c18e2096046`. Its forward endpoint prefix is unchanged. I bound the PR 118 foundation to blob 3b7a6bde… and independently reconstructed the retained common section: the old mask is removed, and the old split hint is replaced by a first-remaining-point fallback. The action-soundness and checker-soundness proofs remain intact; soundness is conditional on each actual Boolean check, not on the choice of heuristic.

I checked both exact masks and every generated state/proof edge. Each case has 512 Lean leaf computations and 511 binary split nodes; the 117/118 cases also have 4/3 forced nodes. All 2053 nodes are reachable and each child expression agrees with its choose/erase proof argument. The 1024 leaves still require decide +kernel. No C++ output is trusted by the proposed Lean proof. No sorry, extra axiom or native_decide appears, and the final OMA.solution declares the original H4 literally.

No mathematical or static construction blocker was found. Lint success and these checks do not replace elaboration, the 1024 actual kernel computations, the original target guard or the final axiom audit. Those remain the required next gate before any kernel-checked or canonical acceptance claim.
