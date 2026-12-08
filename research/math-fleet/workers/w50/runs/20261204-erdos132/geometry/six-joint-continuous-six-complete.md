# The five six-chord one-parameter sextuples

Assume six designated sites are the only sites on their common circle and the full configuration realizes at most eight distances. A separate theorem handles further sites on this circle. Period specializations changing the generic chord or projection pattern pass to the discrete section census. The following are rigorous upper bounds for a putative counterexample, obtained from the datasets in six-joint-hosted-receipts/continuous-six-chords-summary.json.

| Chart | Off-axis records | Axial records | Finite atoms | Order bound |
|---|---:|---:|---:|---:|
| 2 | 65 | 606 | 167 | 15 |
| 5 | 0 | 702 | 373 | 16 |
| 7 | 11 | 764 | 350 | 15 |
| 19 | 14 | 761 | 347 | 16 |
| 39 | 156 | 976 | 232 | 16 |

An off-axis observer has six distinct spokes to the pins and at most two values can be fresh. Three old spokes among the first five determine the observer by Cramer's rule; at least one further spoke must match an old value. On an axis the number of distinct anchor projections is six minus the number of reflected pin pairs. Four projections guarantee two old values and determine the signed radius by subtracting their equations. On charts 5,7,19,39 every symmetry axis has this property.

Chart 2 has one exceptional axis (exponent sum,phase sum)=(3,0), with three projection levels. Its six original pins come in distinct reflected pairs and lie off that line. The five-collinear theorem allows at most four sites on this line in a putative counterexample. Reserving the four places before taking the small atom upper bound forces a full mutual-palette comparison for previously coarse leaves. The 167 atoms have upper 7,8,9,11 on 7,12,120,28 atoms respectively, so the total population is at most 11+4=15.

Chart 5 has nine generic rational axial functions. Outside all finite atoms this gives at most six pins, their center and nine additional sites. At each exceptional atom include all generic formulas with defined denominators and every isolated site; when equality of coordinates changes split the atom. The exact joint mutual-distance comparison then gives upper bound seven on 360 atoms, eight on twelve, and nine on one. The reported upper bound 16 comes from the generic parameter stratum.

Run `node verify_six_joint_coordinates.js --precheck 2 5 7 19 39` to reproduce the five rows. The blob-pinned receipt summary is at c74c2ea7617e3d8734d12e88a02a0944993cf3ac. The companion seven/eight-chord table is in six-joint-continuous-high-complete.md. The three lower-chord continuous sextuples are separate. This is an ordinary exact computation.
