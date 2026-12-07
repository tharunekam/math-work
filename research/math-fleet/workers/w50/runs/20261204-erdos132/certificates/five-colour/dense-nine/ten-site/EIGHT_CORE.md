# Eight-point cores in a ten-point counterexample

Let a ten-point set have exactly two rare distances. Choose a rarer one, allowing either if the multiplicities are tied. Its multiplicity is at most six. Suppose that an eight-point subset avoids this distance. Its four-colour realization is one of the fourteen retained rows 5507–5520. Write the absent colour as 4 and adjoin the two external vertices. The result below exhausts this case at the level of exact finite computation.

The first pass considers all 390,625 length-eight spoke words at each root. It excludes words with an impossible four-colour six-subset or with three distinct intersections of two circles. This leaves 47,180 single spokes over all roots. For the two-spoke completions a five-bin count gives 12,392 candidates. Exactly 3,811 fail the double-circle test and 7,099 fail a six-site four-colour chart. Of the 1,482 remaining candidates, 1,461 already have an impossible five-site four-colour induced word. The remaining 21 contain a five-site signed polynomial obstruction. Four distinct original certificates suffice.

| Original certificate line, counted from zero | Occurrences among the 21 | Mixed Gram minors |
| --- | ---: | ---: |
| 215 | 1 | 4 |
| 229 | 18 | 6 |
| 243 | 1 | 7 |
| 251 | 1 | 7 |

`node check_eight_rooted.mjs` regenerates every count and every displayed terminal from the SHA-checked catalogue. It independently multiplies out the original four multivariate identities with arbitrary-precision integer coefficients and verifies every site/palette relabelling. It also verifies that it regenerated `TenEightTerminal.lean` exactly. The generated Lean sources prove the four planar exclusions via the mixed Gram determinant and transfer them to all 21 ten-site colourings. The stock Lean job is scoped to the four identities and 21 physical obstructions. The complete enumeration above currently has an independent JavaScript receipt.

The four records in `four-five-site-certificates.json` reproduce the original integer certificate data. The full source SHA-256 and all terminal site and colour maps are in `eight-rooted-final.json`. The source lists the author, determinant conventions and checker. [Alon Amit and Claude, certificate source](https://github.com/alonamit1729/planar-distance-sets/blob/c2b14bc8c617fbcb1ef8eea993b1185acc4d5642/seven-distances/certificates/level5.jsonl)
