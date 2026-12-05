# Single physical chamber exchange

For a nonsingular indexed integer basis, Cramer's replacement determinants test membership in the selected column lattice exactly. If an integral matrix is surjective and the selected lattice is proper, some actual column is outside it. When every outside column admits an index-one replacement, the resulting physical selection is injective and agrees with the original choice at every other slot. The theorem also accepts a direct divisibility-or-unit certificate, and its finite index types include the empty case. Applied to the original physical boundary matrix, this is the final algebraic step in the five explicit fifth-index examples.

The source is `0466c48a36de94f5dc53beb25ce71f8a154567e7`, blob `6bbcd721234d7ee1025d34bb03150d837ff49091`, SHA-256 `8a45cc6304c9a29e88fdb596a548e69074fb019680c039b84a5d8b397e49f159`. The strict checker staged the canonical statement and both registered reductions from `d314939e40a7987218d7041dba0cf77aa8226ec8`. All three guarded invocations exited zero. The module command was `lake env lean -DwarningAsError=true -o .lake/build/lib/lean/SingleChamberExchange.olean SingleChamberExchange.lean`. Its stdout was empty. Lean (version 4.33.1, aarch64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release) [Hosted job](https://github.com/tharunekam/math-work/actions/runs/47526212263/job/145693227935)

Artifact 15937675319 contains 4,583 bytes. Its complete ZIP was independently downloaded and checked against SHA-256 `c4a9be465e6c516e22b238d066b55804944de1fb12cd62705881424439829925`; the archive retains the canonical input, command, stdout and axiom logs. [Immutable receipt](https://github.com/tharunekam/math-work/tree/1a6611940db04176b07e0e4349f69230907fb8cd/research/math-fleet/support/mo364725-single-chamber-exchange/receipts/47526212263-1)

```text
'W112.SingleChamberExchange.cramer_image_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SingleChamberExchange.outside_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SingleChamberExchange.replacement_matrix' depends on axioms: [propext, Quot.sound]
'W112.SingleChamberExchange.injective_of_selected_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SingleChamberExchange.single_chamber_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.SingleChamberExchange.exchange_from_determinants' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Signed by `mo364725-single-chamber-exchange-20261205t1310z`, generation 1, 2026-12-05 14:34 UTC.
