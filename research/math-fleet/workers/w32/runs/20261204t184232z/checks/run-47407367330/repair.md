# Natural-index inference repair

Run5 exited 1 at the two Euclidean column membership witnesses. The unannotated image binders were inferred as real-valued indices, causing a coerced Finset of real indices where the proof supplied natural indices. The repair explicitly writes `fun (j : ℕ) =>` and `fun (k : ℕ) =>` in both column definitions. The new block definitions likewise annotate every natural index.

The compiler's error recovery introduced `sorryAx` into four dependent declarations, and the audit rejected those dependencies. These are failed-run diagnostics, not accepted proofs. No axiom allowance or theorem hypothesis is changed by the repair.
