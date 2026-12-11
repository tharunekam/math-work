# The conditional Erdős 107 H2 implication

Lean 4.33.1 elaborated the original theorem `OMA.E107CompactProof.target_from_checks`. The stock `leanchecker` then accepted its object and each of the seven other objects in the source projection. The final theorem's axiom report consists of `propext`, `Classical.choice` and `Quot.sound`.

The theorem assumes, for every `i : Fin 990`, that the reconstructed final clause for the frozen selected base, raw rows, unit signs and branch decisions equals the empty clause. It concludes the registered parent’s geometric proposition H2. The source that defines the finite checks, their decidability instance and the conditional theorem, including the theorem's full proof body, was copied byte-for-byte from frozen V6. This verification supplies no proof of the 990 numerical equalities.

## Reproduce

Extract the archive. Provide the root directory of a stock Lean 4.33.1 installation to the following command. On Linux the executable should report Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

```sh
python3 replay-core.py /path/to/lean-4.33.1-linux
```

The driver verifies the input hashes, regenerates all eight Lean files, validates their hashes against the checked receipt, compiles with warnings as errors, runs the independent kernel checker on every object, and validates the final axiom report. It writes the source files, objects and logs to a fresh temporary directory. The option `--work` selects an empty output directory. The observed original commands, resource measurements and diagnostics are in `logs/`.

## Source binding and proof adaptations

The full source is `verification/e107-reduced-9538/final-candidate/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean` at `tharunekam/math-work` commit `4bad743801321f5359f9486352567862126fe4e4`. Its SHA-256 is `aa31b6ff6c9c504b39757ba267abad09db128101d98ee9335c8dc39e52215222`. The adapter uses all original definitions with mathematical content and both concrete numerical input tables. The separate command in `project-core.py` shows every source change.

| Component | Source and interface |
| --- | --- |
| Registered H2 | The full definition is copied from canonical parent Git blob `d059dd3b395b1106ce8620566f0614a5247c4f27`. Its only mathematical Mathlib dependency, the `Relation.ReflTransGen` inductive type with its two constructors, is copied from Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. A local notation spells `Nat` as `ℕ`. Auxiliary Mathlib tactic attributes are omitted. |
| Geometry | The aliases and all chain, reachability and row-law definitions come from V6 lines 7–332. The `Point := Fin 16` declaration is reused from the integrated lookup module. The expressions `Nat.lt_trans` and `Classical.byContradiction` replace a Mathlib field spelling and tactic. |
| Atom lookup | The previously checked flattened lookup uses the same table and all six constructors. The valuation module repeats the identical original table so its private name is locally available. An explicit definitional `change` lets the original case proof use the imported table lemmas. |
| CNF rows | The original row definitions and selected-row semantics are retained. Two four-element `fin_cases` invocations are expanded into exhaustive natural-number cases and five `tauto` invocations use core `grind`. Two unused simp arguments were removed for strict warning checks. |
| Resolution, trace and selection | V6 lines 335–447, 2738–2973 and 2977–3022 are copied, including the soundness of replay for an arbitrary valuation, unit clause validation and preservation by subset selection. |
| Branch decisions | V6 lines 1717–2735 are copied, including all numerical constants and the original packed branch-decision decoder. |
| Final composition | V6 lines 3024–3404 are copied. The classification, table valuation, exact selected mask, private complete predicate, decidability instance and theorem body retain their original source bytes. |

This is a local kernel replay of the conditional mathematical statement with a projection of the pre-existing parent definition. A separate workflow imports the actual registered canonical parent and compiles all 3,404 original prefix lines together. It has a separate outcome and evidence. The complete official proof submission also contains `every_case` and `OMA.solution` after these lines.
