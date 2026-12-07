# The final two signed ranks when the last rank has at most 71 elements

For n≥4, write g_j(n) for the number of matrices of length j in SL₂(ℤ/n) with the original generators S, S⁻¹, T, T⁻¹, and D for the diameter. Then

    g_D(n) ≤ 71    implies    g_(D-1)(n) ≥ g_D(n).

The new cases are fully paired terminal sets of signed sizes 68 and 70. The result through 67 is at b106d448b10cba5a0d02ea5e097a577df9f680c8. The separate calculation through 72 when unpaired terminal elements occur is at c972c56482e4f9e63c47a7dda5eed56bee8d1291. A fully paired terminal has even cardinality. Together with the complete original finite-level ranks through 1340, this gives the implication at every level. Adjacent comparisons at an arbitrary radius and larger fully paired terminal masses remain open.

## Reduction to a reflected component problem

For the remaining levels n≥1341, projectivize each fully paired terminal and write K=g_D/2. Retain the same right and left marks. A failure of the last comparison gives the reflected, exposed, marked-neighborhood obstruction with capacity at most 2K−1, as in the through-67 proof. In particular, if disjoint right components with sizes k_i have right closed neighborhoods of sizes c_i, the global allowance b=2K−1−Σc_i is nonnegative. The marked images have in total at most b additional sites outside these neighborhoods. Local tests may allow each marked image its own b exceptions, which only enlarges the possibilities. The principal systole lower bound 50 at all remaining levels implies the earlier folded-component lower bound 75, exceeding the budgets 67 and 69. Every component required in the census therefore has an integral chart. The entry-difference gcd tests keep every integral equality that can occur up to sign at some remaining level.

The stable profile recurrence lists all size partitions capable of fitting this budget. The reflected spectrum refines each partition by the right sizes and the allowable involution action. A tag (site count, right size) with odd multiplicity requires an individually invariant representative. A pair that is exchanged may use any unrestricted shape with that tag.

| K | Deficient size partitions | Refined spectra | Two components | Three components | Four components | Tested two-component orientations | Disjoint near placements | Far shape pairs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 34 | 102 | 96 | 58 | 36 | 2 | 60 | 34,464,521 | 40,809 |
| 35 | 123 | 98 | 56 | 41 | 1 | 56 | 31,772,084 | 36,151 |

For connected components, the two-center even census at K=34 tests 4,250,694 connected fixed-axis parameter choices and 5,876,608 connected exchanged-axis choices before the exposure screen. The split by axis counts rooted parameter choices and may count equivalent shapes. At K=35 the odd centered census has 245,896 exposed choices at right sizes 64, 66, and 68. No connected case at either K has both required marked types.

For two components use the integral relative placements at distances 3 through 4+2b and the remote cross-embedding obstruction. In the individually invariant case, the coherent reflection equality hδ(g)=gk is necessary for one reflection to fix both components. Its modular entry test precedes the full marked-coverage test. In the exchanged case use the unrestricted owned shape and its reflected partner. No near placement passes both mark types. All far shape pairs fail the single-component, cross-translation, or quotient-trace tests, including both orientations when a tag repeats.

The precise three-component deletion and remote-translation arguments are in `three-component-deletions-34-35.md`. All 77 three-component rows are covered. The only four-component rows consist of a large invariant component and three six-cycles. Their proximity graphs and explicit counts are in `three-hexagon-component-exclusion.md`.

## Reproduction

Within this directory run `node verify-terminal-through-71.cjs` for the archived census and obstruction checks. Add `--replay` to recompute integral profiles, connected and disconnected shapes, placements and matrix tests and compare all detailed outputs against the saved exact JSON. To replay a single two-component interval run `node verify-reflected-pair-shard.cjs 34 0 5`, with rank, inclusive start and exclusive end as arguments. Different intervals may be verified independently.
