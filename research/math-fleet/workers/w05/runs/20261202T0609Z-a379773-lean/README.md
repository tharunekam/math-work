# The sharp powerful-record threshold in OEIS A379773

The complete corrected theorem is proved in Lean: every strict record of the original divisor-pair statistic greater than **293388480000** is powerful. The bound is sharp: that integer is a strict record and is divisible by 11 but not by 121.

The standalone proof is [CorrectedA379773.lean](formal/standalone/CorrectedA379773.lean). Its independently expanded source guard is [ExpandedAudit.lean](formal/standalone/ExpandedAudit.lean). The modular full proof and its independent guard are included too. The proof uses the original registered arithmetic predicates unchanged.

| Export | Meaning |
| --- | --- |
| `A379773.corrected_tail` | Every record integer strictly above 293388480000 is powerful and is not a prime power. |
| `A379773.corrected_indexed_tail` | Every record at registered index 70 or above has that property. |
| `A379773.sharp_boundary_record` | 293388480000 is a strict record. |
| `A379773.sharp_boundary_not_powerful` | The threshold integer is not powerful. |

The positive OEIS sequence places the threshold at index 68, so its corrected tail begins at index 69. The registered Lean sequence also counts zero as an initial record; its corresponding first index is 70. The value-based theorem avoids any dependence on this offset convention.

The separate checked supplement [PositiveIndex.lean](formal/PositiveIndex.lean) proves the precise transport after removing zero: `aPositive n = a (n+1)` for every `n ≥ 1`, `aPositive 68 = 293388480000`, and powerfulness of `aPositive n` for every `n ≥ 69`. Its two audited conclusions have the same three standard axioms.

[PositiveDefinition.lean](formal/PositiveDefinition.lean) also proves that these positive records are exactly the records defined by comparing only positive eligible integers. Thus the indexing correction does not introduce or discard a positive record.

## Verification

All source modules, all 596 explicit competitor rows and all 100 finite rank/exponent cases passed strict Lean compilation. The standalone file then passed a separate complete strict compilation. The final audit checks the conclusions at independently spelled-out types and prints their transitive axioms. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`; the imported original conjecture's placeholder is not a dependency.

The runtime is Lean 4.33.1, formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The source statement is the exact canonical file, SHA-256 `cd7d5b66e835eb18048dbd443affdfe8f41e70794789177cc2497fde2dae9715`. [Reproduction instructions](formal/standalone/README.md) describe the module layout and commands. The assembly script reconstructs the standalone byte for byte from the included modular sources; its input manifest records every source digest.

The kernel computations close a proved exhaustive search, rather than imposing a cutoff on the theorem. After the exceptional exponent one is removed, lengths at least 17 are excluded uniformly using exponent replacement, rational inequalities, Bertrand's postulate and 80 explicitly checked primes. Lengths 1 through 16 satisfy finite exponent caps. Every pruning condition in their search has a proof of soundness. The cached numerical search is proved equal to the abstract exhaustive search.

An independent Python audit parses the actual standalone data and verifies every competitor with a separate four-state divisor count. It checks all 100 rank/exponent calls and replays 52,894 nodes without an uncovered case. The written proof also has a separate 51-witness certificate verified by both an 82,338,172-vector C++/GMP enumeration and a 127,458-box Python traversal. These external checks are independent evidence; the Lean theorem does not assume their outputs.

## Attribution and external status

Michael De Vlieger posed the OEIS conjecture. Sudharsan Rajendiran supplied the original registered formalization. xor2k's [earlier PR 113447](https://github.com/lefttosolve2/open-math-agents/pull/113447), at commit `6ff3c495df1585d5683b918829c3a394b5e7ce78`, supplied the literal counterexample, four-product count formula, exponent rearrangement and finite prefix through the endpoint. The reused statements and proofs are credited in the sources. The new contribution is the uniform exclusion of every later counterexample.

This is a corrected theorem, distinct from the false literal catalog statement. There is no claim of an official verdict for an unregistered target, canonical merge, or external acceptance. A maintainer must determine the appropriate linked registration or other supported home for this solved extension. The previous contributor's disproof is preserved.

The [complete written proof, three-page paper and independent certificates](https://github.com/tharunekam/open-math-agents/tree/6ff7d7d381e40c0b267e13da5010986513db23f1/research/math-fleet/workers/w05/runs/20261202T0529Z-a379773-corrected-tail) are frozen separately. The [adversarial source and architecture review](formal-review.md) records the exact quantifiers, both exhaustive rank regimes and the distinction between mathematical verification and canonical disposition.

The investigation, exposition, implementation and formal proof development used AI assistance.
