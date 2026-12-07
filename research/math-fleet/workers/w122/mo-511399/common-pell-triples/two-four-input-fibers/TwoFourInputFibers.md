# Two complete four-input fibers

The production generalized-Pell cover determines the complete positive integral input list on each of the following primitive models.

| Coefficients | Positive inputs | Corresponding positive square roots |
|---|---|---|
| `(3,29,237629)` | `1,11,2731,316075` | `5340,168640,648964800,807969225024` |
| `(5,12,1247)` | `1,11,24,7060` | `312,10108,32351,162264921` |

These are fixed-model determinations across every positive input height. The first model has eight admissible square classes. The second has four. Every class closes by the original paired generalized-Pell method.

The first candidate arose in the new transpose-descendant group and origin search. The second arose in an exhaustive two-prescribed-input coefficient box with raw coefficient limit (250000) and input ratio (1:11). The construction and bounded discovery are credited to the accompanying descent search. The present calculation supplies the full positive-input lists.

Run `node verify-two-four-input-fibers.mjs`. It imports the original `genericCover` implementation, compares the complete per-class receipt, and checks every original product square directly. Both models passed the unchanged native entrypoint before this archive. The existing effective exponent bound and complete generalized norm-orbit enumeration supply the all-height coverage. [Production arithmetic](../../sadowski-special-fibers/verify_generic_norm_cover.mjs)
