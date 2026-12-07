# Order 31 finite certificates

Run the following in this directory from the worker checkout.

    node inverse-histogram.js
    node energy-controls.js
    node replay-prefix-duals.js
    node replay-stock-prefixes.js order31-outer-prefixes.json order31-second-outer.json

The first program computes all 88 coefficients counting assignments of each even squared displacement through 174 in two ways. One recurrence extends a prefix and inserts the increasing completion. The other reads the word from its right end, adding the weight h−d for each newly determined inversion (h,d). Sorting an adjacent inversion lowers the squared displacement by exactly twice its weight, so the final weighted inversion sum is half the displacement. The two recurrences agree on 185103813434992717 assignments, including the identity. They also agree with direct enumeration of 46233 words at orders 2–9. The order-31 reflection panel was regenerated separately at its normal entry point. Its successive thresholds are 530, 198, 178, and 176. Every larger even energy is covered by the earlier reflection bound.

The ordinary archive covers each first distance 10–30, and for first distances 1–9 it additionally covers second distances 13–30. Each leaf is recalculated by the existing prefix verifier. These two sets are disjoint. The extra price certificates use 63 four-block tangents and contain 151 distinct three-label prefixes that admit low-energy assignments. Each rational tangent gives lower integer prices c[d,k] for the logarithmic score. Nonnegative mu and row and column potentials satisfy A[d]+B[k]≤c[d,k]+mu(d−k)^2 for all 900 edges. Fixing an edge permits its nonnegative slack to be added to the full-assignment dual. The baseline includes the tangent intercept and subtracts 175mu. Thus every positive prefix score closes all its completions of energy below 176. The reflection bound covers the rest. Each potential and score is replayed with arbitrary-precision integers. The 151 cylinders account for 151×27! strict assignments, including 374433682529 below the reflection threshold. Some intersect the ordinary outer archive. Do not add the counts of the two archives without taking the union of prefixes.

The unrestricted natural and swap-12 Gibbs references by themselves gave no additional depth-three closures. The group-size and budget-guided profile experiments also left the tested hard single-distance cylinders undecided. Neither observation is used for a strict comparison. The remaining inner sectors are open. This directory contains finite mathematical certificates. The original two-part upstream statement still requires a complete Lean proof.
