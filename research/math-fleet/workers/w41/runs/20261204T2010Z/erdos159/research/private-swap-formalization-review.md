# Private-swap formalization review

Reviewed at 2026-12-04 21:51:21 UTC for worker w41, generation 2, run `w41-20261204t2143z`.

## Review scope and independence

This note records a hand review of the exact six files below. The reviewer
`/root/upstream_refresh` authored `C4PrivateSwap.lean` and its guard, so the
discussion of those two files is self-review. The same reviewer independently
reviewed `C4PrivateBalance.lean`, `PrivateBalanceAxiomGuard.lean`,
`C4PrivateLoss.lean`, and `PrivateLossAxiomGuard.lean`, which were authored by
other agents.

The separate agent `/root/private_balance` independently read the swap module.
That review found the documentation qualification described below and no
mathematical error. Its report was an agent hand review, not an independent
kernel execution.

The hand-review outcome is: **no concrete mathematical gap or weakened
hypothesis was found in the reviewed statements**. This is separate from
compiler acceptance and the axiom reports.

## Immutable source binding

All six local files were read back independently through the GitHub connector
at math-work commit
`ccf76cf4ed0a32158f0c05b604e35680e78a8175`.
Every returned source matched the corresponding local UTF-8 file exactly.
SHA-256 values were computed from the local file bytes.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `C4PrivateSwap.lean` | 8379 | `c6872132a3480e19a681cfd4debf6e531c4c94bdf99bf83aa2755212a1e5d405` |
| `PrivateSwapAxiomGuard.lean` | 3191 | `c0a66d2c8eb0dcfe5b096b100d6d136f045b3330d0f7e799f457f1cdc1aab072` |
| `C4PrivateBalance.lean` | 6562 | `224af7fdd71d4dde6690c389a1fe9bf3e19dc5767e93c186d3b3c20b8a9da548` |
| `PrivateBalanceAxiomGuard.lean` | 4151 | `d3382911b6dffc312678f3dfe3172602ed9be838de58aac2804c22e9ab3c4d3f` |
| `C4PrivateLoss.lean` | 8372 | `832d53085d08e17758d9756ece1770713c4c961b5e3464834d479653e76e53e9` |
| `PrivateLossAxiomGuard.lean` | 4892 | `50b847d05b103eabdaf5c86efae371fa22713a238ef2076cdbbc87837308afe6` |

The exact source directory is
`research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/`.

## Swap identities

The private-swap independence argument checks all four old/new endpoint
possibilities. An edge from the replacement `x` to a retained old root would
contradict the uniqueness clause of `PrivateNeighbor`. The cardinality proof
uses that `x` is outside `I` and that the removed vertex belongs to `I`.
Together these establish preservation of maximum cardinality. The reverse
private relation is also exact: the removed root has only `x` as a neighbor
in the new independent set.

For an unchanged root `u`, a new private vertex is outside the old set because
it is adjacent to `u ∈ I` and `I` is independent. It avoids `x` because
`x` is a distinct member of the new set. Its old neighbors can only be
`u` and the removed vertex `v`. Splitting on adjacency to `v` produces the
two alternatives in `privateNeighbor_swap_of_ne_iff`; both converses
explicitly verify exclusion from the new set.

The unchanged-root theorem intentionally does not require `v ∈ I`.
It remains true in that generality. The interpretation of its second
alternative as exact old support `{u,v}`, and disjointness of its two
alternatives, require `v ∈ I` in addition to the theorem's `u ≠ v`.
The corrected docstring states this qualification. No theorem hypothesis or
proof was changed for that correction.

For the new root `x`, a new private vertex other than `v` must lie outside
the old set. Maximum-independent-set domination supplies an old neighbor.
Every such neighbor must be `v`, because any other old neighbor remains in
the swapped set and cannot equal `x ∉ I`. This proves one direction of the
replacement-root formula. In the reverse direction, the already verified
private-fiber clique lemma makes every old private vertex other than `x`
adjacent to `x`. The removed root itself is handled by the reverse private
relation. The finite-set identity and equal-cardinality corollary remove
`x` and insert `v`, with the required membership and exclusion established.

Neither swap identity assumes C4-freeness. Maximum cardinality is used for
the replacement-root identity, but not for the unchanged-root identity.

## Independent review of positivity balance and existence

The finite-set gain/loss identity is the equality of the two decompositions
of `A ∪ B`. Both disjointness proofs are supplied. The inequality follows
from the exact identity and the assumed nonincrease in cardinality, without
a potentially lossy use of natural-number subtraction.

`positivePrivateRoots` filters the roots in `I`; it does not count outside
vertices. `IsPrivateOptimalMaximum` quantifies over every maximum independent
set, which is the required global primary objective. It does not assert a
secondary private-cardinality optimum.

The existence theorem considers the finite family of all maximum independent
sets. The family is nonempty by Mathlib's maximum-independent-set existence
theorem. `Finset.exists_max_image` selects a member maximizing the exact
positive-root cardinality. Its signature was checked directly in pinned
Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`,
`Mathlib/Data/Finset/Max.lean`:

```lean
theorem exists_max_image (s : Finset β) (f : β → α) (h : s.Nonempty) :
    ∃ x ∈ s, ∀ x' ∈ s, f x' ≤ f x
```

The implementation supplies all three arguments in the correct order and
uses the resulting inequality on every maximum set. Empty graphs are included;
no nonempty vertex-type assumption is introduced.

The erased-root inequality cancels one known positive root from each side
using the two exact `card_erase_add_one` identities. No disjointness of the
old and new positive-root sets is assumed. The subsequent membership lemmas
identify both erased sets on the same surviving roots; exclusion of `x`
from the old set is used explicitly. The final swap balance receives maximum
cardinality and the reverse private relation as explicit inputs. The loss
module discharges both through the swap lemmas.

## Independent review of exact losses and orientation exclusion

`privateSwapGains` and `privateSwapLosses` are the two finite-set differences
after erasing the exchanged roots. Their membership lemmas retain all three
conditions: surviving root, old positivity or its negation, and new positivity
or its negation.

The positivity criterion splits a surviving private fiber into an old vertex
that avoids `x` and an eligible two-support replacement. Therefore an old
zero-private root gains precisely through a replacement.

In the forward loss criterion, every old private vertex must be adjacent to
`x`; otherwise the unchanged-root formula would preserve positivity.
Distinct `x` and `u` then share every old private vertex as a common
neighbor. `CommonNeighborUnique` forces the nonempty old fiber to be a
singleton. The proof also excludes every eligible replacement. In the reverse
direction, the singleton is removed by adjacency to `x`, and the explicit
absence of replacements rules out the other source of positivity.

This argument correctly needs only independence plus common-neighbor
uniqueness, rather than maximum cardinality or a separately assumed
private-fiber size bound. A singleton that loses its old vertex and gains a
simultaneous replacement is not counted as a loss.

The one-orientation exclusion supplies an actual new private witness.
For a two-support vertex avoiding both representatives, the two-orientation
theorem applies this result twice, reversing the order of the support
disjunction in the first orientation. The pairwise root inequality is
reversed consistently. No representative-edge counting claim is included
in this theorem.

## Signature guards and verification status

The six reviewed files contain 28 named theorem reports: nine for swaps,
ten for balance including existence, and nine for losses. Their independent
guards spell out the claimed conclusions. The balance guard expands global
primary optimality, and the loss guard expands the replacement predicate and
keeps absence of a simultaneous replacement in both loss criteria.

The previous verified baseline remains unchanged: 16 modules and 63 named
axiom reports, source commit
`e5959b660477a6e1849824c7e3b6cad879440277`,
[run 47424429086](https://github.com/tharunekam/math-work/actions/runs/47424429086).
The archived baseline receipt remains
`verification/attempt-10/receipt.json`, SHA-256
`768d73d9a98e698aa7e653acaa4ffdb78c60cfbe9483be86288b62fdb1b34f3e`.
This review does not rewrite or replace that receipt.

The reviewer directly observed
[run 47431971129](https://github.com/tharunekam/math-work/actions/runs/47431971129)
at source `54d59d56cfee44e92673682152234a5450c96f59` while compilation was
in progress. At that observation, job `145387301701` had completed the pinned
runtime setup, and its log download still returned BlobNotFound. The root
agent subsequently reported successful completion and is preserving the
original receipt. This reviewer did not independently inspect the completed
artifact or axiom stdout.

An immutable source read confirmed that the balance module in that earlier
run did not include `private_optimal_maximum_exists`. Its success therefore
cannot certify the newly added existence theorem or the loss module.

The complete new source packet at `ccf76cf4ed0a32158f0c05b604e35680e78a8175`
contains 19 modules and 91 named reports. The root agent is responsible for
its fresh kernel run and original evidence. This note records hand review
of its exact source; it does not claim final acceptance of that packet.

## Remaining mathematical scope

These results formalize the exact one-swap interface, existence of a
primary-optimal maximum set, gain/loss accounting, and the simultaneous
replacement qualification. They do not control support entirely in
zero-private roots, establish the desired fixed positive exponent, or
complete `Erdos159.erdos_159`. The root proof remains subject to its unchanged
statement and official checker gate.

