# Independent hand review of the exact two-support assembly

Reviewed at `2026-12-04T22:03:58Z` by the `private_balance` proof agent.

**Outcome:** the final weighted theorem, its literal signature guards, and
the revised gain/loss membership proofs pass independent mathematical and
source-level inspection. Kernel verification of this newly assembled packet
is still pending at the time of this review. This document is not a compiler
receipt and does not assert that the Erdős 159 root has been proved.

The reviewer did not author `C4TwoSupportBudget.lean` or `C4PrivateLoss.lean`.
The reviewer authored the earlier balance and orientation-counting helpers;
the independence claim here concerns the final assembly, its guards, and the
root agent's membership-proof correction, not an independent re-authoring
of every dependency.

## Exact reviewed bytes

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `C4TwoSupportBudget.lean` | 8682 | `57a23145636dd4cfbb2a15f54cc0eb1c502a6765a887c6e9d948efd5059b6370` |
| `TwoSupportBudgetAxiomGuard.lean` | 1989 | `7b436ae215014685901eabf4bfff68b7ed7fe4dee4a2cf2c00f1dd8a0c92102e` |
| `C4PrivateLoss.lean` | 8472 | `41e0bf101e5eea400ce2015e7f1cd1519008b246ff423874e15c0b1e8fea867b` |
| `PrivateLossAxiomGuard.lean` | 4892 | `50b847d05b103eabdaf5c86efae371fa22713a238ef2076cdbbc87837308afe6` |

Dependency bytes used in the inspection:

| File | SHA256 |
| --- | --- |
| `C4MixedGainCounting.lean` | `5a4bc6794787045c25b0e04abe57710948c036003da2746427468a4f86a71e3e` |
| `C4LossOrientationCounting.lean` | `d80ef6e23f9d9dd2e6829d14a525949c9a08d1c5ee454918eed885b65453b81c` |
| `C4OrientedBudget.lean` | `1e8597c2df88f25fff15b2bafd976f080957e83fded8c063b05873115e48e0d5` |

## Statement and hypothesis audit

Write `J = positivePrivateRoots G I` and let `H` be the actual simple graph
on the root subtype `J`, whose adjacency is `G.Adj (p a) (p b)`. The theorem
counts finite families `A` and `M` and concludes

`2 * A.card + M.card <= 2 * H.edgeFinset.card`.

Its assumptions retain all the necessary structure:

1. `I` is a maximum independent set with maximal positive-private-root count
   among all maximum independent sets. The guard expands this optimization
   into its maximum-set and universal cardinal-comparison clauses.
2. Each positive root has its chosen private representative. There is no
   assumption that every root of `I` is positive.
3. Every `A` vertex has exactly two distinct old support roots, both positive,
   and avoids both selected representatives. The guard expands the complete
   `SwapReplacement` predicate, including outside membership and exact
   support containment.
4. Every `M` vertex has exactly one positive and one zero-private support
   root, and avoids the positive root's representative. Distinctness follows
   from their opposite positive-root membership conditions.
5. Common-neighbor uniqueness is explicit. The established baseline bridge
   relates this graph property to exclusion of an actual non-induced C4.

The guard contains no assumed cardinal capacity, no weakened conclusion,
and no all-private-root shortcut. It uses the genuine `edgeFinset.card` of
the representative graph.

## Proof-chain audit

### Far positive support forces an actual representative edge

For two distinct support roots, the selected representatives are private
and avoid the outside vertex. The earlier maximum-set exchange theorem
therefore forces some representative edge inside that two-root set. The
four endpoint cases reduce that edge to the edge between the two selected
representatives. Same-endpoint cases are correctly excluded by distinctness.

### The edge family and its capacity

`F` is a filter of `H.edgeFinset`, restricted to edges with a witnessed
outside vertex in `A`. In particular, diagonal unordered pairs never enter
the count. `FarPairWitness` records the whole old support and both avoidance
conditions in a form invariant under swapping the two endpoints.

Each vertex of `A` is covered by the common-neighbor fiber over an edge of
`F`. Each such fiber has at most one vertex by common-neighbor uniqueness.
The finite-union bound therefore proves `A.card <= F.card`. This argument
does not assume an injection or an edge-count estimate: it proves the
needed capacity from the explicit cover and the actual fiber bounds.

### Exclusion of every actual loss orientation over `F`

Suppose the ordered roots `(a,b)` form an actual loss and `s(a,b)` belongs
to `F`. Its witness has exactly those two support roots, and avoids both
representatives. It becomes a private replacement at `b` after swapping
`a`, contradicting that loss. The source correctly invokes the first
component of `two_support_excludes_both_losses` for this arbitrary ordered
pair. Because `a,b` are universally quantified and `F` uses unordered edges,
the argument excludes both orientations without an additional symmetry
assumption or reuse of one orientation as two losses.

### Combining the two budgets

`private_loss_oriented_budget` gives

`2 * F.card + sumLoss <= 2 * H.edgeFinset.card`.

The separately proved mixed-vertex theorem gives `M.card <= sumLoss`.
Together with `A.card <= F.card`, these are precisely the linear natural
number inequalities needed by the final `omega` step. No disjointness of
abstract charging budgets is silently assumed; the disjointness needed for
the weighted count was proved at the actual dart level.

## Revised private-loss membership proofs

The two revised proofs expand the definitions all the way to membership
in erases, inserts, set differences, and positive-root filters. They no
longer depend on a specialized swapped-erase rewrite firing before the
general erased-root rewrite.

From `hx : x ∉ I`, the explicit hypothesis

`hux : u ∈ I -> u ≠ x`

correctly follows by transporting `u ∈ I` along a hypothetical `u = x`.
After the listed simplifications, both goals are propositional tautologies
using `hux`. The same existential private-neighbor predicates occur on both
sides, and the statements have not changed. No concrete remaining type,
orientation, or Lean API issue was identified by inspection. An actual
compiler run is still required to confirm elaboration.

## Scope and remaining gate

The assembled result is the exact weighted two-support estimate from
`lex-two-support.md`. It does not control supports wholly in zero-private
roots or mixed supports of size at least three. It does not supply a fixed
power improvement for the general Ramsey root.

Acceptance of these Lean helpers requires the pinned compile, independent
literal guards, and named transitive-axiom audit on these exact bytes. Root
submission additionally requires a complete proof of the unchanged
official root and its separate canonical checker receipt. Neither outcome
is asserted by this hand-review document.
