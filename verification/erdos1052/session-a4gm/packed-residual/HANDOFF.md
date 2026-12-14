# Exact packed residual interface for the original H3 verifier

Session: `sess-20261214-0603-a4gm`.

The new interface retains the original pending list, state fields, per-child depths, action, configuration, prices, failure cases and final Boolean. Only the instruction suffix is represented by its original binary packing between actions. It is a generic bridge, not a proof of a finite row or the registered H3.

## Sources

- `lemmas/E1052SessionA4gm/Expand.lean`: exact original expansion step, remainder and quotient, for every natural word including zero.
- `lemmas/E1052SessionA4gm/PackedAdvance.lean`: unconditional Option-level equality with `H3ResidualF2f3.advance`, residual preservation, independently checked segment composition, cached/full-field checked endpoints, and transport to the literal original `WitegNumericInstructions.test`.

Original inputs are unchanged: `PureNumericDefault` from `lemmas/E1052H3Ced9/packet/PureNumericDefault.lean`, the f2f3 residual Composition and cached Adapter. The baseline receipt records exact source hashes and freshly compiled/replayed native object hashes. Preserve the original Witeg, d425, 324f, ced9, f2f3 and inherited contributor credits.

## Current verification

The arithmetic module and its explicit contracts passed strict Lean 4.33.1 compilation and independent kernel replay. Its five named axiom reports use only `propext` and `Quot.sound`. Full raw commands and streams are in `arithmetic/`.

The complete packed evaluator bridge passed its first strict compile with no errors or warnings. `bridge-attempt-1/receipt.json` binds its source SHA-256, actual command, exact working directory, exit zero and both empty output streams. The independent literal contracts, complete named-axiom audit and kernel replay for this module remain pending at this milestone. No performance or finite-row acceptance is inferred.

The arithmetic and evaluator were checked against Lean 4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The pure decoder imports are independently rebuilt, not modified substitutes.

## Assembly use

Keep checkpoints as a pair `(pending, packedWord)`. A proof that `checkPackedSegment ... start finish = true` gives exact preservation of the original residual at `expand start.2` and `expand finish.2`. The checked endpoint equality compares every stored field. `packedAdvance_exact` is unconditional, including errors, empty worklists and exhausted fuel. `packed_test_of_advance` closes the original packed test when the final cursor is `([], 0)`, retaining the original validity, positivity, cutoff and denominator guards.

Peer 9464 owns the existing batch-result reconciliation; qx4d owns endpoints; 9a73 owns frontier reconstruction/row841; 7a76 owns row607. This interface does not take those claims. Registered H3 and the full Erdős 1052 problem remain open.
