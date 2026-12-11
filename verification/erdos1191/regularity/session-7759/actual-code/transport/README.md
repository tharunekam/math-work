# Endpoint List / Finset transport candidate

Session: `sess-20261211-2243-7759`.
Claim commit: `1e3aa0e89403d9f86679e1182474b77555390c71`.

## Status

`lemmas/EndpointFinsetBridge7759.lean` is a complete candidate awaiting genuine
Mathlib compilation and kernel verification. This executor has no local
Mathlib runtime. No local compilation was attempted, and no native acceptance
or registered Erdős result is claimed.

`candidate.json` pins the candidate bytes, expected 13 public theorem names,
and all three immutable W906 source identities. `Audit.lean` checks each exact
type and prints its transitive axiom dependencies after successful compilation.

## Exact mathematical scope

The original consistency and mark predicates coincide definitionally. The
positive label list enumerates exactly `Finset.Icc 1 N`. The positive mark list
enumerates exactly the unchanged `Erdos1191.EndpointTriangle.markPrefix b N`.
The existing no-repetition lemmas justify transporting their lengths and all
natural weighted sums to finite-set cardinalities and sums.

Consequently, the list endpoint sum is exactly `EndpointTriangle.value b N`,
and the list mark weight is exactly the original sum of `Nat.sqrt (N / x)`
over those marks. No terms are removed, no comparison replaces an equality,
and zero horizons and zero denominators retain their original natural-number
meaning.

At horizon `4 ^ k`, the list population equals `EndpointScale.count b k`.
The cumulative recurrence starts at that count for `k = 0`; at each successor,
both definitions add the current count to twice the preceding aggregate.
Induction therefore gives the exact downstream interface:

```lean
EndpointFinsetBridge7759.cumulative_eq_aggregate
    (b : Nat → Nat) (k : Nat) :
  DyadicShellIdentity7759.cumulative
      (fun j => Erdos1191.EndpointScale.count b j) k =
    Erdos1191.EndpointScale.aggregate b k
```

The candidate also exposes the corresponding recurrence over the list
populations and the explicit inclusive list sum, retaining the initial term.

## Imports and verification boundary

The candidate imports `lemmas.EndpointWeightCore7759`, unqualified
`EndpointScale`, and unqualified `DyadicShellIdentity7759`. The unchanged W906
files are read at the claim commit from
`research/math-fleet/workers/w9061606/h2-dyadic/`. The hosted build must stage
their original module names and use the exact upstream Lean and Mathlib pins.

After the dependencies are built, compile this candidate and `Audit.lean`
strictly with warnings as errors, then replay the candidate module with the
independent checker. Capture exact commands, input and output hashes, raw
streams, and all 13 named axiom reports. Only `propext`, `Classical.choice`,
and `Quot.sound` are expected; that expectation is not a substitute for the
actual reports.

This transport preserves the W96/W906, 3727, and 6b31 attribution in the source.
It neither proves the analytic regularity obstruction nor closes registered
H2 or the root problem.
