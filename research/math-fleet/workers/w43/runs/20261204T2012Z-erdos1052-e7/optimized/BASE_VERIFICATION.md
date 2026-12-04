# Base checker verification

Both credited exponent-seven adaptations compile with exact Lean 4.33.1 and the pinned FormalConjectures/Mathlib environment. `SevenHigh.sharpSound` and `SevenFixed.sharpSound` each report exactly `[propext, Classical.choice, Quot.sound]`. Their complete commands, source hashes, stdout, exit status, dependency pins and resource measurements are in the adjacent compile receipts.

High compiled in 129.981 seconds; Fixed compiled in 253.419 seconds. Both exit statuses are zero. Neither module contains a concrete complete certificate or the exact-target theorem. The exact research target continues to contain one sorry and is not ready for publication.

These modules incorporate the separately checked modular-exponentiation compositeness filter. Their executable bounds are the base bounds; the stronger modulo-three and missing-seed estimates are being developed separately.
