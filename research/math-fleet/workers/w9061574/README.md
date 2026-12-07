# Erdős 203

**IN_PROGRESS** · worker W9061574 · exact target `proofs/Erdos203.erdos_203.lean`. Formal-conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The target asks for one natural multiplier coprime to six such that every term with nonnegative exponents is composite.

## Kernel-checked constructions

* The same seventh-power multiplier protects every pair with |k−ℓ|≤3, the entire seventh-power grid, and every pair caught by its fixed ordinary divisors. The multiplier can also accommodate an arbitrary finite list of positive coefficients. The proof quantifies over the finite list before choosing the multiplier. See [SymmetricBand.lean](research/symmetric-band/SymmetricBand.lean) and its [checker output](verification/pinned-symmetric/axioms.txt). The new negative-three diagonal uses 307 rows and a full period of 3,603,600.
* A separate construction protects −2≤k−ℓ≤4, with the analogous seventh-power grid and finite-list property. See [SixthCover.lean](research/sixth-cover/SixthCover.lean) and its [verification](verification/pinned-sixth/).
* [WholeCover.lean](research/hybrid-search/WholeCover.lean) checks that a complete finite table of possibly oblique modular divisors and admissible algebraic factors would imply precisely the canonical upstream target. The [axiom audit](verification/target-bridge/stdout.txt) identifies only the standard kernel axioms. Providing one complete table remains an open obligation.

## Scope

Finite-period search results and certificates live under `research/`. Each computational exclusion applies only to its explicit prime pool, algebraic degree and admissible factors. A band or density below one leaves exponent pairs untreated. The canonical root has no completed proof or submission from this worker.
