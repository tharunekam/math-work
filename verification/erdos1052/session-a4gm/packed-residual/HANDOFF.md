# Exact packed residual interface for the original H3 verifier

Session: `sess-20261214-0603-a4gm`.

The new interface retains the original pending list, state fields, per-child depths, action, configuration, prices, failure cases and final Boolean. Only the instruction suffix is represented by its original binary packing between actions. It is a generic bridge, not a proof of a finite row or the registered H3.

## Sources

- `lemmas/E1052SessionA4gm/Expand.lean`: exact original expansion step, remainder and quotient, for every natural word including zero.
- `lemmas/E1052SessionA4gm/PackedAdvance.lean`: unconditional Option-level equality with `H3ResidualF2f3.advance`, residual preservation, independently checked segment composition, cached/full-field checked endpoints, and transport to the literal original `WitegNumericInstructions.test`.
- `lemmas/E1052SessionA4gm/ScanBridge.lean`: exact equivalence with the inherited packed worklist scanner, including its one extra terminal-check tick, and transport of that scanner's successful Boolean test to the original Boolean test.

Original inputs are unchanged: `PureNumericDefault` from `lemmas/E1052H3Ced9/packet/PureNumericDefault.lean`, the f2f3 residual Composition and cached Adapter. The baseline receipt records exact source hashes and freshly compiled/replayed native object hashes. Preserve the original Witeg, d425, 324f, ced9, f2f3 and inherited contributor credits.

## Current verification

The arithmetic module and its explicit contracts passed strict Lean 4.33.1 compilation and independent kernel replay. Its five named axiom reports use only `propext` and `Quot.sound`. Full raw commands and streams are in `arithmetic/`.

The complete packed evaluator bridge and seven independently written literal contracts passed strict compilation. All 28 named declaration/contract axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. A separate native `leanchecker --fresh --verbose PublicAxiomAudit` replay returned exit 0 in 96.386 seconds, rebuilding the imported closure in an empty kernel environment. `independent-native-2/` retains the exact commands, source/object identities and raw streams. Its original harness verdict is deliberately preserved as failed: the harness incorrectly expected one verbose line per import although this checker reports only the target with `--fresh`. The separate reconciliation record authenticates the actual successful command and corrects that logging expectation without changing any proof, output or old receipt. The earlier multiline-axiom-parser failure is also preserved in `independent-native-1/`.

`ScanBridge.lean` and its two explicit contracts separately passed strict compilation and native target replay. Complete evidence is in `scan-bridge/`. The scanner theorem uses `fuel + 1` on the scanner side: a scanner with zero fuel rejects before checking an empty worklist, whereas `packedAdvance` with zero fuel returns its cursor. Omitting this offset would make the claimed equivalence false. The final acceptance bridge preserves all four original test guards.

All three owned Lean sources have zero `sorry`, `admit`, native-decision proof shortcuts or new axioms. These are exact generic research-support interfaces; no finite row, registered H3, official stock-check acceptance or performance improvement follows from this packet alone.

The arithmetic and evaluator were checked against Lean 4.33.1 (compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The pure decoder imports are independently rebuilt, not modified substitutes.

## Assembly use

Keep checkpoints as a pair `(pending, packedWord)`. A proof that `checkPackedSegment ... start finish = true` gives exact preservation of the original residual at `expand start.2` and `expand finish.2`. The checked endpoint equality compares every stored field. `packedAdvance_exact` is unconditional, including errors, empty worklists and exhausted fuel. `packed_test_of_advance` closes the original packed test when the final cursor is `([], 0)`, retaining the original validity, positivity, cutoff and denominator guards.

Alternatively prove the inherited `E1052H3Ced9.PackedWorklist.test mode w cell = true` and apply `original_test_of_packed_worklist_test` directly. This exact transport supplies the missing Boolean conclusion of the earlier packed scanner without changing its numerical program.

The pure source SHA-256 bindings are:

| Module | SHA-256 |
|---|---|
| Expand | `a5e83ef53e0e061cb1374f1a25753f7111c927b81fd9dad6b13ed77f1326ac7f` |
| PackedAdvance | `0201d59d4118e1b6d33e8d78e66115650718dab768304709070c15eee0e6d056` |
| ScanBridge | `f35e1e331eb6d97b2a22dc6a219017585c7d39078d7c565a3fad61203c504ec5` |

Peer 9464 owns the existing batch-result reconciliation/streaming charge-floor helper; qx4d owns endpoints; 9a73 owns frontier reconstruction/row841; 7a76 owns row607; 3beb owns rows631/634/640; b3e8 owns registered assembly. This interface takes none of those claims. Session a4gm separately claimed exact row696 at `d1df1c88b5df39b1ef771448a775e10c177f76c4`; its numerical result is separate from this completed generic interface. Registered H3 and the full Erdős 1052 problem remain open.
