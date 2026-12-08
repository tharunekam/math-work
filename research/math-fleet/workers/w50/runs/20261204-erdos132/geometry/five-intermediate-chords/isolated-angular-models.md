# Five circular pins with four, five, or six chord lengths: isolated angular models

Let a finite planar set have at most eight distances. Suppose it contains five points on one circle. Under the existing six-concyclic and five-collinear results, the remaining counterexample search at order at least 17 may assume that these are exactly the five sites on that circle and that every line contains at most four sites. The bounds below use both reductions.

The direct angular covers in `cover-4.json`, `cover-5.json`, and `cover-6.json` record torsion terminals and continuous families. Only terminals with exactly the indicated number of internal lengths are needed for that level. A specialization of a terminal cannot acquire an additional chord class. The 38 terminals with zero free parameters have the following independent upper bounds.

| Internal lengths | Isolated terminals | Maximum size allowed by the calculation |
| --- | ---: | ---: |
| 4 | 10 | 16 |
| 5 | 11 | 15 |
| 6 | 17 | 11 |

A calibrated observer belongs to the center, the intersection of two circles about distinct pins with old squared radii, or the intersection of a pin bisector with a circle of old squared radius about a pin. The finite bank includes both signs of each real quadratic intersection over the maximal real subfield of the host cyclotomic field. It tests membership in the original circle, coincident candidates, and each candidate's distinct new spokes. The final pairwise palette calculation uses isolated real intervals. Merging intervals that overlap only enlarges the family allowed by the eight-color bound.

For six old lengths only two fresh spokes are available. Away from the bisectors the five spokes are distinct. On a bisector a noncentral point has at least three distinct spokes. Thus every such observer is calibrated. For five old lengths an uncalibrated site must lie on a bisector with at most three projection values. Every rigid terminal has at most one such line. Add at most four sites to the calibrated maximum, which is at most eleven.

For four old lengths an uncalibrated point off all pin bisectors has five distinct spokes and hence at least one old spoke. It lies on a circle of old radius about a pin. A noncentral point with repeated spokes lies on a pin bisector. When an uncalibrated site is chosen, none of the bisector spokes can be old and at most one spoke off the bisectors can be old. The point therefore adds three or four fresh lengths. The rational charts parametrize these seed circles and lines, up to the symmetries of each marked host. With eight known lengths every subsequent spoke must lie in the palette. With seven known lengths at most one further value is available, including possible repeated occurrences. The word and pencil checkers treat rank-one and central cases separately, track exceptional roots by exact polynomial operations, and grade the resulting point banks under the pairwise palette budget. Each circle also has a separate chart-at-infinity check. Over all ten hosts the computation covers 224 charts and 4,846 supports. The ten order bounds in host order are 12, 12, 12, 16, 11, 16, 12, 12, 12, 16.

The replay entry point is `check-intermediate.js`. The JSON in `finite-4`, `finite-5`, `finite-6`, and `four-fibers` records each comparison. These bounds leave the positive-dimensional angular models for their own analysis. They are mathematical and exact-computation checkpoints; they do not provide a Lean proof of the root statement.
