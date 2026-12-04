# Independent m5 input review

Reviewed proposal: `a84506fe2f3cd4077a3120982ab421c67d6a2da0`.

A separate reviewer reconstructed all eight immutable packet parts, checked their sizes and hashes and the complete archive hash, inspected the original `seam33.py` encoding, and independently regenerated all physical lower incidences and exact DIMACS bytes. The 402 canonical signatures induce 299 interfaces and 1,860 distinct lower placements. The independently emitted formula has 8,134 variables, 121,520 clauses and 1,649,251 bytes, SHA-256 `0939cf47cb329f8be4e8b7bcb727538097c1a54433d9c2ad701b813af374c4b5`. The interface map hashes to `efd6f4c6fd4b2c56cf615f24765d6a8b11b67d7aded90e77a33cff5d4f3353ef`.

The review required explicit whole-board left–right reflection for the six representative top-hole patterns. The 299 masks and their reflected masks are disjoint, so they must not be described as all physically oriented masks without this symmetry step. The README now states the step.

Exact-one physical coverage, both polarities of the selected occupancy mask, and the at-most-nine prefix counter were reviewed. SAT certifies only a lower witness until its matching upper packing is reconstructed. UNSAT requires a complete trace and independent empty-clause replay. No solver result or Lean verification of this reduction is asserted by this review.
