# Erdős 19 research checkpoint

The registered target is `type_of% @Erdos19.erdos_19`. The worker root
calls `solution_of_remaining` and leaves one proof obligation. The
working tree contains no official full-root submission.

## Foreground handoff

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
