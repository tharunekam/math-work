# Erdős 19 research checkpoint

The registered target is `type_of% @Erdos19.erdos_19`. The worker root
calls `solution_of_remaining` and leaves one proof obligation. The
working tree contains no official full-root submission.

## Original foreground handoff

The original w64 run released its operations lease at commit
`745f9dc3e2ebefc66d9b674afc7383b7bf56e301`. The problem desk accepted
release of the corresponding lead lease on 2026-12-05 at 03:18:40 UTC.
The final foreground checkpoint is the
[integrated checker receipt](receipts/47472098626/receipt.json). The
worker branch remains marked IN_PROGRESS because the mathematics continues.
When the current desk and operations record show no subsequent live owner,
the next run can acquire the next lease generation and continue this branch.
Postscripts archiving the completed hosted checks belong to the released
foreground run.

For the public team board, use
`GET https://lefttosolve.com/api/desk/board?problem=Erdos19.erdos_19&since=0`.
The pinned upstream tree and its checker are recorded in the receipts.
The catalog and checker trees were unchanged on upstream commit
`ad998dbc474cac63701ddb9cdae9335b68af5207`.

* The [immutable checker receipt](receipts/47471481771/receipt.json)
  establishes the original graph chromatic-number equality under the
  uniform density criterion and bounded multiplicity criterion. It also
  checks that solving the complementary cases suffices for the precise
  registered root.
* The [mixed-density checker receipt](receipts/47472030202/receipt.json)
  verifies `VariableDensity.lean` and `VariableRange.lean` through the
  canonical graph statement. At n=1000 the proven ranges include 29006
  shared vertices of multiplicity four, or 11916 shared vertices of
  multiplicities four and five in any mixture.
* Branches not covered by the numerical tests include dense affine-type
  configurations with easily colorable parallel classes. The explicit
  packing in [AffineResidual.md](AffineResidual.md) gives a test case.
  A claim that the surviving numerical hypotheses alone imply a
  contradiction would fail this test.
* The rank-two branch still includes arbitrary mixed support families.
  The canonical first reduction already handles any ordering in which all
  larger supports are intervals. [IntervalSupports.md](IntervalSupports.md)
  identifies its exact Lean declarations. The local pair-list arguments
  address additional degree-restricted cases.

Continue with the dense packings or the pair residual and check the
existing R1 descendants before developing a new adapter. The [worker's
Actions history](https://github.com/tharunekam/math-work/actions/workflows/w64-erdos19.yml)
and per-run archived receipts distinguish complete kernel verification
from the outstanding unrestricted theorem.


## Second run on the sparse pair branch

Generation 2 renewed the exclusive operations and problem-desk leases and checked the
existing reduction catalog before working on the pair-support problem. The subcubic
list-coloring proof already occurs in the upstream small-block reduction.
[SubcubicPairs.md](SubcubicPairs.md) identifies the declarations. An arbitrary proper
heavy coloring can fail to extend even on a pair forest, as witnessed by
[GridPrecolor.lean](GridPrecolor.lean). Coloring the sparse heavy supports injectively
restores the stronger Hall inequalities used here.

The [forest receipt](receipts/47474859382/receipt.json) verifies that the original
graph has chromatic number n whenever at most n heavy shared supports remain and
the pair graph is acyclic, with no bound on its degrees. The [core-coloring
receipt](receipts/47475122021/receipt.json) also covers a fixed subcubic pair core
with arbitrary forest attachments, and the four-blocker estimate. A receipt scopes
its result to the precise checked commit, including its full transitive axiom audit.

[GlobalPairLists.md](GlobalPairLists.md) gives the Hall threshold and examples.
[NearFullPairs.md](NearFullPairs.md) proves the n−1 extension by allowing two
disjoint pairs to share a color. [EqualPairs.md](EqualPairs.md) proves the n-pair
extension on paper; in the two-blocker case the only tight crossing subfamily
is a complete rectangle, whose exceptional four-cycle has two available colors
per edge. For the formal status of each implication use the newest receipt and
the current checker run. The [n−1 checker receipt](receipts/47476242764/receipt.json) verifies 81 modules
and 617 declarations, including the exact graph theorem for arbitrary pair structure
when n≥8, there are at most n−1 pairs, and at most n heavy supports. The same
build verifies the degree-two core with arbitrary forest decorations.
The general sparse problem beyond these cases and the
dense high-rank residuals are still open in this branch.

On 2026-12-05 the canonical main commit
`0d02968fa8a042d0164a56089aefa4f26c50ae0d` retained checker tree
`ff744ae408df214f4bc01bdc9f7de86c2468d33c` and catalog blob
`a9ce8999fa8f93813d0477e74a15f82f63133996`, both matching the pinned receipt.

For the next lease holder, check the w64 branch tip and the latest Actions run. The
mathematical proof for n pairs in [EqualPairs.md](EqualPairs.md) now uses an elementary
four-cycle argument. [TwoTransversalIntegration.md](TwoTransversalIntegration.md)
lists the precise remaining Lean connections for the case of two common transversals.
[NearFullPairs.md](NearFullPairs.md) gives the weighted star argument for exactly
one common transversal. The newest code also treats a matching given one palette
color and the case of exactly n pairs without a common heavy transversal. The
checked n−1 theorem and its complete kernel log are in the receipt linked above.
If an archived receipt predates a helper, verify that helper at its own commit.

The final [generation 2 receipt](receipts/47477825820/receipt.json) covers all 90
modules and 767 declaration audits at source `e3af0d6a8b80e1e127347646f46c007a1faaa904`.
The graph equality for n pairs with no common heavy transversal, the matching
criterion, both sharp finite examples, the three-blocker equality cover, the
rectangle saturation theorem, and its four-cycle coloring helper are kernel-verified.
For each one, the raw build and axiom log is in the receipt directory. The remaining
work is the exact graph theorem outside the recorded criteria, starting with the
unassembled one- and two-transversal branches for n pairs. The operations ledger
and the live site board determine lease ownership for the next research run.
