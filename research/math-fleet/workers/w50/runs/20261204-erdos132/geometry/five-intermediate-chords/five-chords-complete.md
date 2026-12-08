# Five concyclic sites with exactly five chord lengths

Suppose a finite planar set with at least 17 sites and at most eight distinct distances contains five sites on one circle whose ten pairs determine exactly five chord lengths. Then two different distances each occur on at most as many unordered pairs as there are sites.

We may use the earlier four-collinear and six-concyclic counterexample exclusions. The angular terminal classification in `cover-5.json` gives eleven isolated shapes with five chord lengths and six one-parameter families. The isolated shapes have the earlier upper bound 15. The separate moving-family angular degenerations in `five-singular.json` have upper bound 12 on the calibrated bank; their weak-line allowances were previously checked. The moving parameter is the rational stereographic coordinate of the free unit phase. The endpoint at infinity repeats a pin or falls into a lower-chord case.

## Boards containing a calibrated three-fresh-spoke site

Call the five pinned chord lengths old. At most three further colors can occur. A calibrated observer lies on two pin circles of old squared radius or on such a circle and a pin-pair perpendicular bisector. If it introduces three fresh colors, adding it to the pins supplies the entire palette of eight nonzero colors. In a labeled family the ten choices of two distinct pins and the ordered old radii give 250 templates. The old-radius pin and a repeated pair of other spokes give a further 150. Taking actual relabelings of the angular family and testing the circle, zero, and distinct-color guards gives 1,133 admissible seed classes across the six families.

A seed lies on an affine line and satisfies its old pin-circle quadratic. Work in the resulting rational or quadratic function field over the angular parameter. Three fixed noncollinear pins determine every observer from its three named squared spokes. Each has eight choices, giving 512 Cramer words. Their denominators are invertible away from the angular degenerations. The first norm equation and the remaining named-spoke constraints give finite angular supports except for identically consistent words. In the filtered calculation the necessary factors of the first norm are successively intersected with both other pin-spoke disjunctions. Both the filtered and unfiltered projections preserve the original candidate set.

The generic bank and its edge colors are compared in the function field. On an ordinary angle a candidate that introduces a ninth color requires a coincidence between two of nine different lengths. All those collision fields are retained for the generic clique bound. Additional sites at a fixed exceptional angle require distinct surviving Cramer words. For each retained real irreducible angle polynomial, the fixed-field replay checks both seed roots when distinct, verifies the nondegeneracy of the marked palette, and enumerates every compatible subset. Because all eight named colors remain distinct and nonzero, two true sites cannot have the same residue position. Different classes remain distinct in the verified images.

| Angular terminal | Labeled-template orbits | Admissible seed classes | Class–field bindings | Largest calibrated board |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 130 | 93 | 1327 | 12 |
| 3 | 400 | 320 | 6590 | 13 |
| 4 | 210 | 180 | 4124 | 12 |
| 5 | 400 | 320 | 6549 | 13 |
| 6 | 225 | 141 | 1880 | 12 |
| 7 | 113 | 79 | 1103 | 12 |

## Boards without a calibrated three-fresh-spoke site

Outside all pin bisectors five spokes to the five circle sites are distinct. If at most two are fresh, three are old and determine the point rationally. On a bisector having at least four projection levels, an observer with at most two fresh levels has two different old levels. Subtracting their equations on that line determines the signed coordinate. An uncalibrated site with three fresh levels has no old spoke, so it belongs to a weak bisector with three projection levels. Any other remaining point lies on a weak bisector or in the rational bank just described.

Each weak line contains at most three sites. The rational bank plus this line capacity excludes every phase for terminals 0, 3, 4 and 5. On terminals 0 and 6 a generic cardinality count initially overestimates the possible outside-line sites. Testing their pairwise colors reduces the generic condition to a finite list of angular collision fields. Over all six families the weak-line calculation grades 2,155 terminal–field bindings, including 25 remaining phase fields on terminal 6 and one on terminal 7.

For those 26 fields consider first an observer on a weak line with no old spoke. It supplies all three fresh colors as functions of the signed axial coordinate. Over the exact angular number field each of the 512 Cramer words gives a univariate norm condition and three palette disjunctions. Squarefree gcd subdivision tests whether ten distinct extra records can hold at the same seed. The optional center and the six marked sites account for the other seven places at order 17. Across the 77 weak directions in the 26 fields no parameter supports ten records. The per-axis receipts are `five-chord/weak-atoms-6.json` and `five-chord/weak-atoms-7.json`.

Finally suppose every weak-line observer has an old spoke. Its axial coordinate is a root of a known quadratic for one of the three projection levels and one of the five old colors. At a good split prime the degree, discriminant and pairwise common-root tests preserve every distinct possible root on each line. The exact finite-field clique calculation adds all those roots and the characteristic-zero rational outside-line records. The largest order across the 25 fields on terminal 6 is 11. The order bound on the remaining field of terminal 7 is 7. The final receipts are `five-chord/low-6-extended.json` and `five-chord/low-7-extended.json`.

The consolidated result is `five-chord/all-family-results.json`. The 21,573 calibrated class–field bindings and all weak cases have a definitive result. `PlaneTrilateration.lean` proves the three-spoke uniqueness and determinant-scaled Cramer formulas used by the computation, with its official Lean 4.33.1 receipt in `receipts/20261208-plane-trilateration-native.json`. The complete classification here is an ordinary geometric and exact-computation result. The unrestricted Erdős 132 finite assertion remains open.
