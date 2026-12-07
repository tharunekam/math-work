# Forty-point boards with at least 22 points in one half

Among four-term-progression-free subsets of the 90 labelled sites with cardinality 40, exactly 247 have 22 points in the first half, 17 have 23 points there, and none have 24 points there. The full decimal masks in `equality-22-through-24.json` take site 1 as the least-significant bit. Reflection about the middle of the 90-site interval exchanges the two half populations. It gives 264 further distinct boards with 22 or 23 points in the second half. These 528 physical boards form 264 reflection pairs. Translation is counted separately whenever the occupied physical sites differ.

| First half | Second half | Free first-half masks | Terminal states under the preliminary capacity bound | Reconstructed physical boards | Free boards | Occurring spans |
|---:|---:|---:|---:|---:|---:|---|
| 22 | 18 | 265,779 | 176,191 | 5,347 | 247 | 88–90 |
| 23 | 17 | 2,892 | 5,907 | 264 | 17 | 89–90 |
| 24 | 16 | 2 | 0 | 0 | 0 | — |

The search visits the same complete first-half catalogue as the interval upper-bound proof. In each terminal state it branches on the far sites of an explicit forbidden progression. If every child has induced capacity below the required far population, the state is exhausted. If the deletion proof leaves a live child, the verifier reopens the original far mask and generates every internally free far subset of the exact required size. It retains every joined 90-site word that passes the direct physical progression test. Each board has a unique first-half mask, near mask and far mask, so its increasing-order search branch is unique. The verifier separately checks cardinality, half population, every physical difference and duplicate masks. [Upper-bound verification and prior W382 credit](Population21.md)

Run `node verify-equality-22-through-24.cjs` to reproduce all three ordered catalogues. The other possible half populations of a 40-point board are 21+19 and 20+20, together with their reflections. Their exhaustive classification is separate from these totals.
