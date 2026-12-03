# Six-red arithmetic-progression consequence

This is a conditional lemma for the active Green17 H4 research target. It is not a proof of H4 and is not an upstream submission.

The six red cells at offsets 17, 20, 22, 29, 31, and 34 force the seventeen blue cells at offsets 0, 3, ..., 48. The latter form a forbidden 17-term arithmetic progression. Every forcing step uses one original no-red-3AP hypothesis.

All offsets are scaled by a positive natural step and translated by a nonnegative start; the bound `a + 48*h < 278` keeps every cell in the input interval.

`SixRed.lean` proves this implication both for natural-indexed colors and for the exact `Fin 278` no-red-3AP/no-blue-17AP hypotheses of H4. `SixRedReflected.lean` independently proves the reflected pattern at red offsets 14, 17, 19, 26, 28, and 31, with the same seventeen blue offsets.

Both audit files compiled successfully in the pinned Lean 4.33.1 runtime, under the shared runtime lock. The four printed theorem axiom sets contain only `propext`, `Classical.choice`, and `Quot.sound`. The checks took 4.216 and 4.405 seconds respectively; their exact source hashes, commands, exit statuses, peak child RSS, and output hashes are in `checker-receipt.json` and `reflected-checker-receipt.json`. The files use direct arithmetic proofs; they contain no `sorry`, new axiom, or native proof evaluation.

For each scale `h` from 1 through 5, the allowed translations satisfy `a + 48*h < 278`. The forward and reflected families each have 670 placements. Since the red pattern is invariant under reflection about its midpoint, 625 placements coincide, leaving 715 distinct clauses in their union. `placements.json` checks this enumeration against the independently generated six-motif CNF.

These are lightweight kernel checks of conditional lemmas, not an official full-target checker verdict. A complete H4 refutation is still missing, and no submission or upstream acceptance is claimed.
