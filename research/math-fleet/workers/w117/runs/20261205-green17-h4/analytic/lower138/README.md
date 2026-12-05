# Green17 H4 and the 138-cell interval

The exact registered H4 theorem currently has a checked specialization to colorings with 21 through 96 red positions. The signed result is in `../upper/canonical-21-96-signed.json`. Its compiled object has SHA-256 `7a109c2f8d6ad6afff4a861d663fc3167ada07b38a5633290a0f57d713178571`.

## The cardinality-21 case

`Tight139.lean`, `Qualified139.lean` and `HalfDisjunction.lean` prove a restriction on every 278-cell coloring that avoids the two monochromatic progressions and contains at most 21 red positions. At least one 139-cell half contains at most ten reds. Inside that half, take a 102-cell interval and two disjoint 17-cell intervals. The ordinary theorem `Green17Lower102.eight_in_102` supplies eight red points, and each short interval supplies one more. The three remaining positions are blue. Permuting the three intervals and choosing the intervening three positions yields 18 blue positions in the same half. Their zero-based indices lie in the six inclusive intervals 0–2, 17–19, 34–36, 102–104, 119–121 and 136–138.

For every pair consisting of one such position in each half, at least one member is blue. `Green17Tight139.cross_red_excluded` proves all 324 pairs. `139-kernel-receipt.json` records the three warning-free ordinary checks, the source and object hashes, and the already checked eight-per-102 object. Its source input is the actual progression-free coloring on all 278 points. `H4Boundary139.lean` connects the result to the named upstream H4 definition.

## The next lower bound

Two disjoint 138-cell windows fit inside the first 276 positions. A lower bound of eleven per window would give 22 overall. The direct C++ search `range.cpp` visited 2,837,674 states and found no admissible coloring of 138 cells with at most ten reds. The independent prefix-count encoding uses bounds of 1, 2, 3 and 4 reds in consecutive intervals of 17, 34, 51 and 68 cells, followed by the established bounds of 5, 6 and 8 in 73, 85 and 102 cells. These are the only density assumptions. The old `four_left` lemma has an additional at-most-seven-red assumption on its entire 102-cell model.

The checked DIMACS file contains 19,000 clauses and has SHA-256 `39e83598ffe4bd921e035a1374aa7356bbb42b92b8f55ae29b4c2c37aa668756`. The trimmed LRAT contains 11,792 deductions and 525,219 positive hints. Its final empty clause has ID 34475. `trace.json` binds every stored byte. Generate both inputs with these commands from this directory.

```sh
python3 -I typed_interval.py 138 10 density input.cnf
cat trace/part-* | xz -dc > trace.lrat
sha256sum input.cnf trace.lrat
python3 -I propositional/translate.py input.cnf trace.lrat work
python3 -I propositional/connect.py trace.lrat work
python3 -I propositional/originals.py work
```

The generated Lean proof takes the falsifying Boolean equalities for each proposed clause. Each unit hint derives the value of one additional Boolean by cases, using the earlier clause as an ordinary function. The last hint yields a contradiction. The proof does not call an external SAT checker during Lean verification. The independent 64-deduction sample ending at ID 27418 checked all 2,760 hints in Lean 4.33.1. Its compiled object depends only on `propext`. `propositional/actual-middle64-receipt.json` contains its exact source and object bindings and the inventory of the complete retained package.

The 4,257 original clauses used by the trace have 67 typed input groups. `propositional/Typed138.lean` and `Changes138.lean` establish their progression and prefix-count semantics. Every group is then checked against its concrete signed Boolean premises. `propositional/H4From138.lean` derives the named H4 specialization conditional on the 138-cell model refutation. `propositional/Final138.lean` links the geometric and numerical objects. The full 22-red result requires acceptance of that final module.

The exact complete numerical job is run 47521165645. Its independent original-geometric binding job is run 47521946863. The H4 cardinality-21 boundary specialization is run 47520568322. The seven cases for the independent proposed 84-red upper bound are in run 47518231083.
