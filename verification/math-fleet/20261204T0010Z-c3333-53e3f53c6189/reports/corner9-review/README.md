# Recovered nine-by-nine corner certificate

The exact previously published corner formula was reconstructed and its new
certificate was accepted by two independent external validators. This is a
recovery of a known finite prerequisite, not a new full-board search or a
completed formal proof of OEIS A214294.

## Verified finite result

The formula has 482 variables, 13,585 clauses, and 320 legal full-footprint
placements meeting the corner. Its SHA-256 is
`10549d99ee8ec8125776c842fd728202fc1792b1b194df9759b035fbd15beb08`,
exactly the published input. The constraints describe at most one corner hole.
The geometry audit independently enumerates the legal whole-tile footprints
and checks every incidence, collision and sequential-counter clause.

CaDiCaL 3.0.0 through PySAT 1.9.dev24 produced a new proof. The old release used
CaDiCaL 2.1.2; no equality of the old and new proof bytes is claimed. Unmodified
`drat-trim` at revision `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`
accepted the raw proof and emitted positive LRAT with 360 derived clauses.
The release's original positive-RUP JavaScript checker independently accepted
that LRAT and its final empty clause. Reconstruction, solving and both checks
took 0.679 seconds locally, within the recorded 120-second overall bound.

A saved two-hole physical witness supplies a positive control: every retained
tile has a legal full five-cell footprint, the footprints are disjoint, and
the uncovered cells in the nine-by-nine corner are exactly its two listed
holes. This control is preserved in `positive-control.json`; no new SAT search
was needed to obtain it.

## Concrete Lean preparation

`prepare_lean.py` selects exactly the 1,243 original input clauses referenced
by the new LRAT, preserves their source IDs, remaps the 360 derived steps, and
exports `Corner9Review.lean` using the existing `Packing35.Rup` interpreter.
No new premise or assumption unit is introduced. The resulting explicit
database has 1,603 clauses and ends in the empty clause.

The generator replays every RUP step. A separate unmodified `drat-trim -U`
run accepts the exported input core and exported derivation. Independent
actual-Lean-table decoding is recorded by the hosted-packet source reviewer.
These checks do **not** substitute for Lean compilation.

The module's source SHA-256 is
`6a63ecba93427e9a568b1f8e7dbf63acc50a124ce3ffa67ecbe5f5f6228c288f`.
Its three proposed theorems check the steps, identify the final empty clause,
and conclude `Impossible db initialCount`. All remain **uncompiled** until a
genuine pinned Lean run and axiom audit succeed. The physical interpretation
of the input clauses remains a separate formal obligation.

## Reproduction and provenance

The original mathematical source is release `495a5e2f373c278093b098f5fce14fea72b1bca0`
of lania980's corner analysis, preserved in math-work commit
`d29d7f9d190fbd19a99c676c38194ee0cb184cfe`, under the w10 run
`research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/source-audit/release-0937`.
`recovery-result.json` binds the exact copied sources, the one documented
terminal-newline restoration, the input and proof hashes, and both validators.
The original sources were unchanged.

`recover_corner9.py` is an explicitly separate adaptation of the earlier
catalog recovery runner. It uses the same bounds and validator provenance,
with the corner region, one-hole cap and published input hash substituted.
It neither executes the full-board frontier nor modifies any worker source.

In the original review workspace, the sequence is:

```sh
python corner9-review/recover_corner9.py
python corner9-review/prepare_lean.py
python corner9-review/check_export.py
```

The replay uses the exact existing PySAT installation, pinned checker binary,
and frozen source checkout. `prepare_lean.py` imports the pure table-format
helpers from the parent `build_unit446_lean.py`, whose hash it records; that
file is also preserved in the verification-evidence archive. For an independent
validator installation, the actual `.cnf`, `.drat` and `.lrat` files can be
checked directly without importing the generator.

No `official_checked`, publisher-ready marker, lease operation, remote
mutation, canonical acceptance, or completion of the other 39 budget orbits
is asserted by this packet.
