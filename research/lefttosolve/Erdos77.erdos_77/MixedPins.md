# Mixed-color pinning: exact finite bounds and incidence counts

This component concerns finite graphs and the exact pinned Mathlib Ramsey numbers. It does not establish convergence of the diagonal Ramsey roots and does not use the upstream Erdős 77 theorem or its unknown answer.

## Pinning bound

Let G avoid a red k-clique and a blue l-clique. If S is a red a-clique, T is a blue b-clique, a ≤ k, and b ≤ l, define C(S,T) as the vertices adjacent in red to every vertex of S and in blue to every vertex of T. Then

    |C(S,T)| ≤ R(k−a,l−b)−1.

The theorem does not assume that S and T are disjoint. If they overlap, C(S,T) is empty. Otherwise a red (k−a)-clique or blue (l−b)-clique in C could be joined to its corresponding pins, contradicting the original forbidden-clique hypothesis. The exact finite-subset Ramsey property supplies this alternative at the threshold.

For equally sized opposite-color pins, the remaining threshold is diagonal:

    |C(S,T)| ≤ R(k−s,k−s)−1.

The source theorem is `Erdos77Mixed.mixedCommon_card_le_diagonalRamsey_pred`. Its off-diagonal generalization is `mixedCommon_card_le_classicalRamsey_pred`.

## Exact first incidence

For arbitrary finite families F and H of vertex sets,

    Σ(S∈F,T∈H) |C(S,T)|
      = Σv |{S∈F : S⊆N_R(v)}| · |{T∈H : T⊆N_B(v)}|.

Specializing F and H to all red and blue s-cliques yields the closed finite bound

    Σv M_R,s(N_R(v)) · M_B,s(N_B(v))
      ≤ M_R,s(V) · M_B,s(V) · (R(k−s,k−s)−1).

The hypotheses are s ≤ k and both colors being k-clique-free. No criticality or maximality assumption is needed for this upper bound.

## Higher tuple identities

The extension counts ordered q-tuples, with repetitions allowed. If N_R(t) and N_B(t) are their respective common neighborhoods, the two identities are

    Σt |{S∈F : S⊆N_R(t)}| · |{T∈H : T⊆N_B(t)}|
      = Σ(S∈F,T∈H) |C(S,T)|^q,

and

    Σt |N_R(t)| · |N_B(t)|
      = Σ(v,w) |N_R(v)∩N_B(w)|^q.

They hold for every natural q, including q=0, under the ordinary natural-number power convention. The empty-vertex case is included. No distinct-coordinate assumption or binomial normalization is introduced.

The generic intermediate count is `sum_filter_card_mul_swap`. The graph theorems are `sum_family_product_in_commonTuple` and `sum_commonTuple_card_mul`. The associated moment inequalities are developed separately in MixedMoments.lean.

## Scope of the remaining difficulty

The two pin sets do reduce both clique targets at once. Using this reduction to prove convergence requires a quantitative lower bound on the mixed incidences, or other control strong enough to compare Ramsey growth at substantially different scales. The finite upper bounds and exact identities alone do not supply such a bound. Separate lower bounds on the red and blue common-neighborhood moments cannot simply be multiplied: they do not control their pointwise product over the same tuples.

## Verification records

Checkpoint1 freezes the exact pinning bounds. Each later accepted checkpoint freezes its complete source, direct Lean log, and JSON receipt. Receipts record the command, dependency commits, source and module hashes, Lean version, elapsed time, and exit status. Only an independent direct warning-as-error exit-zero check constitutes acceptance; persistent-editor diagnostics are development aids.

## Accepted complete component

Checkpoint3 is the complete 236-line finite component. Its exact source SHA-256 is `10105fadb818e8045836adfe704092355b3ad6b2c7829ebf0cabda6501939e2a`. The canonical MixedPins.lean is byte-identical to that frozen source.

The independent direct command used Lean 4.33.1, `-j1`, and `-DwarningAsError=true`. It exited zero in 79.123 seconds, with nine axiom audits containing only `propext`, `Classical.choice`, and `Quot.sound`, and zero warnings or errors. The exact command and clean output are preserved in MixedPins.Checkpoint3.receipt.json and MixedPins.Checkpoint3.log. The receipt compiles a private byte-identical copy, whose source hash matches both canonical and frozen files. MixedPins.Checkpoint3.manifest.json records the frozen source, receipt, log, and module hashes.

The immutable local import directory is `/tmp/oma-82b69a118bf2-mixed-pins-checkpoint3`. Its MixedPins.olean SHA-256 is `a1baeb3b21da554b7050c03f1cc55b6ffdd147511265c00b4a4474569af61c7e`; its Support.olean SHA-256 is `6a638b2f4d42bda6228d3a5f543589cb58c5d51cc440db3437b76a51fa475976`.

The parent agent handles durable research-branch commits. These helper results do not constitute a full upstream solution to Erdős 77.
