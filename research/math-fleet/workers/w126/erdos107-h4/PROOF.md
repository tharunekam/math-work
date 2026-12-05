# Erdős–Szekeres finite signotope case H4

The registered target is `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4`. The parent reduction is due to Paulo Geyer. Its H4 hypotheses fix both orientations at (10, 11, 12) and (7, 9, 10) to false. W40 and W93 developed the geometric encoding and Lean replay machinery used by this worker.

We compare both complete instances before generating a new trace. Across 1040 variables and 35751 clauses, the only change is clause 35751, from +484 to −484. The H3 DIMACS digest is `4227895ffda7868f9f34c3a524dfc650211db2a50b5d2f24b9b72fdfaf839187` and the H4 digest is `bf14c875b4ee9dd4f8de03e0121c9e940731973774f5665ed1ec68f8a64ef46a`. This independently checks that the new finite search is for the intended branch.

The proof needs three pieces. First derive the geometric clauses from the packet axiom and the seven prescribed orientations. Next derive the empty clause for the negation of the four geometric outcomes using a positive-hint LRAT trace. Finally use the exclusions of a monochromatic positive five-set and negative six-set to extract either joined chain of lengths (4,4) or (5,3). The verification target is the exact H4 proposition in the parent module. It is complete only when the unmodified upstream checker accepts the standalone Lean file.
