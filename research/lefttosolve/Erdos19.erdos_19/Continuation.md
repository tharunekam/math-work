# Erdős 19 research checkpoint

The registered target is `type_of% @Erdos19.erdos_19`. The worker root
calls `solution_of_remaining` and leaves one proof obligation. The
working tree contains no official full-root submission.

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
