# All original signed geodesic moments through radius 29 for every n≥1341

For each matrix x at signed radius r, let w(x) count its shortest literal strings in S, S⁻¹, T, T⁻¹. The seven contiguous modulus packets determine g=Σ1, F=Σw and M=Σw² at every r≤29 and every n≥1341. Missing radius or modulus entries have all three corrections zero. The integral reference is obtained by streaming the full integral projective ball, counting both literal signed lifts, with a separate treatment for zero-entry matrices. It agrees through radius 28 with the previously computed physical signed control. The new integral radius-29 values are g=5,385,076, F=9,381,334,098 and M=240,741,305,371,506.

The radius-29 integral projective half-ball has 7,049,150 representatives and the primitive bottom-row height is 5,116. Distinct integral rows can agree projectively modulo n only for n≤10,232. The candidate interval is covered in seven disjoint packets. Every correction through 28 agrees with the independent earlier all-level census. At radius 29 exactly 2,479 levels have a correction. The largest exceptional modulus is 5,476; at every n≥5,477 all three statistics through radius 29 equal the integral values. The largest population loss is 97,236 at n=1440. The largest losses of word mass and squared word mass are 98,141,568 and 2,823,215,069,184, both at 1347. Maximal projective collision multiplicity is ten, attained only at n=2378.

## First failures of normalized moment growth

Through radius 28, every affected signed sphere has strictly larger per-matrix mean, mean square and variance of w than its integral counterpart. At radius 29 these three statements first fail. Each list below is exact throughout n≥1341.

| Statistic strictly smaller than its integral value | Number of moduli | Moduli when the list is short |
|---|---:|---|
| Unnormalized string mass F | 1,756 | Full list in the JSON summary |
| Unnormalized squared mass M | 94 | Full list in the JSON summary |
| Mean F/g | 8 | 1347, 1359, 1385, 1413, 1441, 1467, 1505, 1731 |
| Mean square M/g | 2 | 1347, 1373 |
| Variance M/g−(F/g)² | 2 | 1347, 1373 |

Each normalized statistic strictly increases at all other affected levels. The squared coefficient of variation M g/F²−1 increases at 234 of the 2,479 exceptional levels and decreases at 2,245. All comparisons use exact integer cross-products.

## New first signed principal relations

Among the 2,479 affected moduli, 723 fold for the first time at radius 29. In all 723 the literal string-mass correction is zero at that first radius. Thus every first relation in these new levels has even length 58. There is no modulus n≥1341 whose shortest nontrivial signed principal relation has length 57. Indeed an odd first relation of length 57 would shorten the 29-letter side at a 28/29 midpoint and strictly decrease the first word mass. Conversely a first equal-depth collision has length 58; the increase in the second moment there counts its based shortest strings by the two ordered midpoint halves. The shorter signed systole multiplicities by length 50,52,54,55,56 remain 43,360,388,3,962 from the earlier signed study.

Run `node verify-signed-layer-statistics-through-29.mjs` for the modulus coverage, radius-28 cross-check and all exact normalized comparisons. The optional `--replay` regenerates all seven signed collision computations. Use the interval packets themselves to recover any requested coefficient.
