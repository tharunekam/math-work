# Restricted cover with a private representative at every root

`C4PrivateCover.lean` imports `C4PrivateChargeCounting`. Its main theorem
`all_private_card_le_three_mul_add_edges` assumes a finite C4-free graph,
a maximum independent finite set `I`, and an explicit function `p` with

`∀ v ∈ I, PrivateNeighbor G I v (p v)`.

Under that all-roots-private hypothesis, it proves

`Fintype.card V ≤ 3 * I.card + (representativeEdgePairs G I p).card`.

The rightmost term counts unordered pairs of distinct roots whose
representatives are adjacent, using the existing literal finite-set
definition. The theorem does not replace this term by an arbitrary
parameter or assume an edge bound.

## Exact cover and budget

Let `P` be the union of all private fibers over `I`, let `S` be the
roots in `I` whose private fiber has cardinality one, and let `Q` be
the vertices with two actual distinct neighbors in `I`.

Maximum size of `I` implies that every outside vertex has a neighbor
in `I`. If it has a second distinct neighbor, it belongs to `Q`.
Otherwise its neighbor is unique and it belongs to `P`. Thus the
whole vertex set is covered by `(I ∪ P) ∪ Q`.

The existing charge theorem gives `Q.card ≤ S.card + E.card`, where
`E = representativeEdgePairs G I p`. Applying that theorem to **all**
of `Q` is the step requiring a private representative at every root.

Every private fiber has cardinality at most two. For each root, its
cardinality plus one if it is a singleton is therefore at most two:

`fiber.card + (if fiber.card = 1 then 1 else 0) ≤ 2`.

The finite union bound and the exact indicator-sum formula for `S.card`
give `P.card + S.card ≤ 2 * I.card`. Combining the cover and both budgets
produces the claimed coefficient three. No disjointness of the three
covering classes is assumed or needed for the cardinality upper bound.
The auxiliary private-plus-singleton budget itself does not require
the existence of private representatives.

## Verification boundary

`PrivateCoverAxiomGuard.lean` repeats the full universe-polymorphic types
and requests an axiom report for both new theorems. The source contains
no proof placeholder or custom axiom. Root-worker compilation and the
emitted axiom reports remain the verification gate.

The all-roots-private hypothesis is not established for arbitrary
C4-free graphs and is not discarded. Empty private fibers are the
unresolved structural case in this route. This restricted theorem
does not solve `Erdos159.erdos_159`.
