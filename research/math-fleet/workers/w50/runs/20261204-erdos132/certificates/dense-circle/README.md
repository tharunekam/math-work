# More than two thirds of the sites on a circle

## Finite application

For 11 or more sites, the finite reduction proves a contradiction from a palette of at most half as many distances whenever more than two thirds of the sites belong to a regular grid of order 4 through 51, and another site lies outside the circumcircle and differs from its center. The dense sites can occupy an arbitrary subset of the grid. The observer can have arbitrary real coordinates.

In `bridge/CircleSpokeAmbient.lean`, `Erdos132.CircleSpokeAmbient.no_outsider` takes the original plane enclosure under a translation, rotation and scale. The root enumerates the grid. The normalization divides physical lengths by the radius. The cardinality of the palette can only decrease under this map.

In `bridge/CircleSpokeDenseApplication.lean`, `impossible` takes the indexed normalized data. Its argument is in `bridge/CircleSpokeDenseCriterion.lean`. Since more than half the regular grid is occupied, the occupied sites intersect each translate, giving every positive polygon chord. Their number is exactly the integer part of half the grid order. Each individual distance from a noncentral point has at most two occurrences on a circle. With the assumed palette, at least three distinct occupied sites must therefore give old chords.

## Specialization and numeric binding

* `cyclotomic/CyclotomicSplitModel.lean` uses the integral ring obtained by adjoining a zero of the cyclotomic polynomial. This ring maps injectively to the complex numbers and maps to the selected prime field. The injectivity argument uses the exact integer minimal polynomial of the primitive complex root.
* `cyclotomic/CyclotomicTrilateration.lean` and `SplitSpecialization.lean` recover both split coordinates from three old lengths. Their common determinant is invertible in the source and target fields. Equal unknown spokes and old chord equalities all persist at the same finite-field point.
* `cyclotomic/CyclotomicExceptionalResidues.lean` shows that a central or unit-conic residue lifts to a central or unit-conic point when three labelled old spokes are available. At primes greater than three, a root produces squared chord one exactly when its order is six. Other old chord equalities lift by the root-or-inverse alternatives and equal orders.
* `bridge/CyclotomicSpokeBudget.lean` bounds new-label counts. The theorem `physical_budget` bounds the number of unlisted residue labels by the number of unlisted physical labels. `bridge/CircleSpokeShift.lean` normalizes an arbitrary old hit to the first table vertex by rotation and a translation of exponents modulo the order.
* `residue-row/CircleSpokeResidues.lean` checks exact natural-number subtraction before reduction. The pinned ordinate follows from the inverse power given by Fermat's little theorem. `residue-row/CircleSpokeFieldHits.lean` identifies the executable count with the finite-field orbit count.
* `bridge/CircleSpokeCertifiedOrders.lean` pairs the existing certified numerical bank with the actual generator of each selected prime field. The group-order test in `bridge/CircleSpokeOrders.lean` enumerates every possible smaller positive exponent using ordinary kernel reduction.

## Independent finite calculations

The direct replay at `split-modular/all-row-points.json` counts every ordinary point of every one of the 48 field planes from the actual W50 bank. It tests every spoke from each point, without using inversion to enumerate the observers. All 678,528 ordinary points and 25,153,792 spokes passed. Each of the 34 loose table bounds can be compared with its exact fixed-prime maximum and attaining point. The sole exceptional cardinality triple is eight total sites, six core sites and order six.

A second independent replay at `split-modular/through-51.json` used different primes and tested old hits together with the largest available classes of unlisted lengths. All 4,167 admissible triples of cardinalities and orders from 8 through 51 passed for eleven or more sites. The minimum margin was one.

## Current source and verification status

The complete symbolic candidate is archived in the held W50 research. Direct finite enumerations above are complete. Remote runs 47820751196, 47822322924, 47823114684 and 47825189762 were queued when this index was written. The positive-order argument in `SplitCircleCenter.lean` was corrected against the literal dependency source at commit 1cfefda9a8408e39561919d68cc548e13f9d7382. A passing kernel receipt for this corrected full chain is still required. The index makes no claim about the unrestricted Erdős problem.
