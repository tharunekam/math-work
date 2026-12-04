# Clean research verification: run 47438727944

Source: e9ffbe5ee03e54d5b65ba953a22e3b713bebd6a7, SHA256 f3bd4a216c83462a1cfaa0dab267aa32b9c457c573a34916fa92ca26e56dfca8. [GitHub Actions run](https://github.com/tharunekam/math-work/actions/runs/47438727944), job 145410554775, run 20 attempt 1.

All 259 named declarations matched the manifest and passed kernel and axiom checks. Compiler exit 0, research exit 0, 518 informational reports, zero Lean errors or warnings, zero stderr bytes. The only axioms used were propext, Classical.choice and Quot.sound.

Two concrete POSITIVE results use upstream minimalCrossDistances on the literal real Euclidean plane:

```lean
Fleet661.minimalCrossDistances_16_le_7 :
  Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 16 ≤ 7
Fleet661.minimalCrossDistances_18_le_8 :
  Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 18 ≤ 8
```

The integer masks, exact cardinalities and disjointness, both full finite squared-distance palettes, and their transfer to the true Euclidean cross-distance cardinality are kernel-checked. At size 16 the spectrum is 1,5,9,13,17,25,29; at 18 it adds 41. The separate claim of maximal size in the entire integer lattice for those specific spectra comes from the finite search and is not claimed as a Lean theorem.

Dependency: `lake -v build FormalConjectures/ErdosProblems/661.lean`.
Compiler command: `lake env lean --json -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxHeartbeats=2000000 -DmaxRecDepth=2000 Erdos661HelpersAudit.lean`.
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release). Compiler SHA256 e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550. Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; lake-manifest SHA256 c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9; audit-source SHA256 5f3a4e9d5a5c3b45b21cbab505938f231956d5ff0897d3716aebed19e1fd2eeb.

The full compiler JSONL, stderr, commands, exit codes, complete public runner log, exact source and manifest are archived here. Build and cache text files are explicitly the tails printed by the workflow. Artifact 15893994786, digest sha256:b0032bd6c9e6fa3e46681f65a98688cebf569844b489dbce3ca171e1c96ffee1, contains the original Actions files. Runner-level Node action deprecation is not a Lean warning.

These finite upper bounds and the exact bounded-capacity criterion do not prove the planar little-o theorem. Root status IN_PROGRESS, one pending root hole, no official exact-root verdict or upstream submission.
