# A214294 certificate integration

The pinned statement predicts 242 tiles at size 35. An unrestricted proof that no compatible placement covers all but at most 15 squares would disprove the statement. A verified 243-tile packing would also disprove it. A 242-tile packing would settle neither the maximum at 35 nor the universal statement.

The standalone exporter reads the canonical DIMACS with SHA-256 `23768599ae410a49433aa27ec2ef1a209e85993aadea2a1f54f5dd8b3905b225`. For a real terminal positive-hint LRAT, run

```sh
python packing-lean/export.py rup packing-computation/baseline.cnf terminal.lrat.xz oeis-a214294.lean
```

If the solver ran on `packing-computation/strengthened.cnf`, pass `--strengthened` to that command and use the original solver's clause numbers. The exporter reconstructs only the reachable extra clauses from their verified local searches. For prefix-and-solver traces translated back to the original 255,372 baseline IDs, use the plain command. Deletion lines and unreachable additions do not affect replay. Reachable RAT inferences need a different checker or a re-elaborated RUP trace. The generator stops on a failed replay, a missing empty clause, or a file exceeding 524,288 bytes. Emit a theorem on the original pinned type only after the official compilation and axiom audit.

For a packing strictly above the conjectured formula, use

```sh
python packing-lean/export.py witness witness.json oeis-a214294.lean
```

The JSON has integer `n` and `tiles`. Each tile is `[row,column,a,b]` with zero-based anchor coordinates and orientation flags `a,b` equal to 0 or 1. External data that records arm offsets as 0 or 2 must divide those offsets by two. The generator verifies board bounds, all occupied cells and the required strict inequality.

The five original geometry/encoding/checker helpers are flattened in `Integration.lean`, which also includes a general lower-witness theorem. Their concrete RUP data decoder carries lengths, variable-size fields, unsigned sorted literal differences and signed hint differences. Each nonempty proof is reduced to the transitive dependencies of its terminal clause. A compact geometric input expands to an actual, validated physical primitive. The recursion in `LocalCuts.lean` requires a pivot inside a putatively fully covered region and branches over every surviving legal placement through that pivot. It declares a branch closed only once all its children close. Reflecting the pivot and ordering branches by the original tile coordinates lets the four board corners reuse one tree without assuming any packing symmetry.

`prefix-size.json` measures the original 39,556-step corner prefix. `local-size.json` measures the 33 physical trees and their 132 ground check declarations. `tree-replay.json` records every reflected geometric certificate passing an independent Python verifier and the rejection of its corrupted control. All are local results; no global empty clause or counterexample packing is in this directory.
