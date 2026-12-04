# Hosted check for a constructive q0_axis0 extension

The five new declarations construct auxiliary values for a boundary assignment whose q0_axis0 signed occurrence sum is 25. The constructed assignment agrees on every ID through 9408 and satisfies the 629 saved clauses in rows 62339–62967. The input contains 49 signed occurrences and the fold processes 46 gates, allocating 92 fresh IDs.

The two prior full runs passed. Fold V4 run 47297606184 compiled eight modules and audited 87 declarations. Q0 soundness run 47299422591 compiled six modules and audited 64. Their five shared Signed dependency modules account for 54 identical declarations. This request recompiles their nine-module, 97-declaration union, adds the extension, and requires all ten exact sources and all 102 allowed-axiom reports. The five extension theorems await their first hosted run.

The dedicated workflow uses the pinned Lean 4.33.1 runtime, 6 GiB and two CPUs. Its source budget is 1,320 seconds, with 180 seconds reserved for the final audit. The q0 soundness source has a 300-second cap and the extension has a 180-second cap. The original three worker sources are authenticated at their recorded commit. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The source packet binds the imported formula to the saved base CNF and the gate order to the actual allocation ledger. Complete receipts, recovery gates and artifact-integrity summaries for both accepted dependencies are in `reference/`. The extension requires its own complete compile and audit. A global assignment for other clause blocks and the official target theorem remain open.
