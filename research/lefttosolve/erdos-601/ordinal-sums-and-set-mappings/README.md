# Ordinal sums and set mappings for Erdős 601

The registered graph question asks which ordinals force an infinite path or an independent set of the whole order type. These source files develop three constructions. The exact-release build is the verification gate for the statements below.

- `FiniteInitialOrdinalSums.lean` treats a finite ordered sum of arbitrary infinite initial ordinals. The proof chooses disjoint independent subsets inside the specified blocks and assembles them in their original order.
- `HajnalBoundedOrdinalStrips.lean` treats products with an initial left factor κ greater than μ⁺ and at most μ columns. The set-mapping lemmas choose a common set of independent rows. `PredecessorMapSharpness.lean` records the obstruction to extending the unrestricted set-mapping claim to the successor endpoint.
- `CountableLimitOrdinals.lean` supplies a constructive countable-limit argument using ordinal normal forms. `AtCofinalOrdinalSum.lean` and `MixedOrdinalSum.lean` treat sums whose block cardinalities are cofinal and a large initial block with a smaller positive limit tail. `SmallOrderCover.lean` gives obstructions to full monochromatic point copies.

For a finite coloring of a rayless graph, one independent set preserves the cardinality of every infinite union of color classes. In particular, it preserves the individual cardinalities of any finite family of possibly overlapping infinite vertex sets. The sizes may differ, including singular cardinals of countable cofinality. The proof assigns each vertex its membership profile. One cell in any infinite union of finitely many cells has the size of the whole union. Applying the disjoint-set theorem once to the infinite cells preserves every requested cardinality simultaneously. The four new declarations passed the auxiliary Lean 4.36.0 kernel. The full replay reported four deprecation warnings in a prerequisite, and the pinned 4.33.1 check runs on this PR.

The 73 proposed Lean files contain 163 named axiom audits. The build loads 27 local prerequisites from immutable worker revision `12e4992bdd671bbcabd7e56ae7d11708edd78d48` and the finite-orientation reduction from the upstream catalogue at `52009956837f8ded82f9617c63135d1970e70f92`. The source manifest binds all 101 modules. The 16 build roots reach all 101, with 238 named audits across the entire build. Lean is pinned to 4.33.1, Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`, and Formal Conjectures to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Each module has its own recorded command, output hash, exit status and axiom report.

The general Erdős 601 classification at uncountable ordinals remains open.

Independent native Lean 4.33.1 replay verified the six corrected proof modules and the three narrowed prerequisites with warnings promoted to errors. All 27 pinned prerequisite blobs were checked against the manifest at the selected worker revision.
