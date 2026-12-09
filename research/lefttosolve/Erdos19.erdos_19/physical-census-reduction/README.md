# From a registered thirteen-point family to the finite mask catalogs

The source of the registered H3 is the parent reduction `reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.lean` in `lefttosolve2/open-math-agents` at `8efba0fca298f311c7c560c3aeacd5af8a34b3cd`. The verifier compares its entire H3 definition byte for byte before compiling the theorem.

`E19PhysicalCensus.present` constructs a duplicate-free list of twelve-bit masks from an arbitrary finite family avoiding point 12. Decoding recovers the original blocks, and the list's pair loss is exactly the sum of its physical block costs. The set cardinality of each decoded block is the number of its occupied mask sites. Linearity and the work on pair savings give the size, distinctness, intersection and budget fields required by `E19CensusOrder.Geometry`.

`E19ArbitraryHole.color_from_census` chooses the missing point from the twelve-point support, exchanges it with point 12, transports all physical hypotheses to this chart, and pulls the final coloring back to the original family. This removes the chart and mask-data assumptions from the final theorem.

`E19RegisteredPalette.exact_H3` has the literal registered H3 as its conclusion. It has two remaining finite premises for a common family of catalogs.

- Every admissible mask family has an isomorphic representative at its own rank.
- Every representative in each catalog through rank eleven has a kernel-checked palette decision.

The finite premises are separate work. The rank-ten and rank-eleven palette corpora and their verification are tracked in #701, #705 and #711. A successful run of this reduction checks 34 modules on Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with the declaration, source and object digests preserved in its receipt.
