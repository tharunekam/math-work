# Exact coverage adapter: arithmetic conditions to the registered Kaprekar statement

This is research documentation. The compact arithmetic tactics and the adapter sources require the pinned Lean compiler and, after complete assembly, the unchanged official checker. They do not yet establish `official_checked` for `oeis-a164735.R1.H2.R1.H1`.

## Source and scope

The recovered bridge is Billy Lubanski's exact reduction at commit `9bcbb465a8b4c731475b6fb589f2a359ad185b46`, path `reductions/oeis-a164735.R1.H2.R1.H1.R1.lean`. It connects the canonical full-width histogram-cycle coverage target to two explicit finite-dimensional integer problems. Its source is retained unchanged as `recovered-billy-coverage-reduction.lean` (SHA-256 `03d44be51a3ce95813c4527f3c75b1e30001dc0d2bf1980e734a652acb285304`). The original parent reductions are credited to Mapika, and Cryptokraken974's recovered full proof is a mathematical and certificate-design reference. This work makes no original-discovery claim.

The first arithmetic problem excludes digit nine from any phase of an unbalanced three-cycle whose zero multiplicities are at most one. The second classifies the resulting cycles on digits zero through eight. The exact recovered arithmetic problems do not assume a leading-zero/full-width condition; the compact queries and their adapters add none. Full-width facts enter through the already-written recovered bridge to the original histogram target.

## Threshold and cast correctness

For a histogram `h : Fin 10 → ℕ`, `K h d` is the maximum, over cuts `j + d < 10`, of the minimum of the lower tail through `j` and the upper tail from `j + d`. `E h d` is zero at `d = 0` and otherwise the natural-number difference `K h d - K h (d+1)`. The center count is the natural-number difference `n - 2 * Σ E h d`.

`ThresholdAdapter.lean` reproduces these definitions. For each `d = 1,…,10`, it expands the finite maximum and finite sums. The known total histogram width converts an upper-tail sum to `n - prefix`. This subtraction is in the integers, and the equality follows from the total-width identity; it does not discard any nonnegativity condition.

Both natural-number differences are translated as integer `max (a-b) 0`. In particular, the adapter never replaces a truncated subtraction by an unrestricted integer subtraction without proof. The finite endpoint bounds are derived from the exact support conditions: `E h 0 = 0`, and `K h d = E h d = 0` for `d ≥ 10`, so a positive endpoint multiplicity forces `1 ≤ L ≤ H ≤ 9`.

Those bounds also justify converting the natural subtractions in the four endpoint indicators (`10-H`, `9-H`, `L-1`, and `L`) to the corresponding integer expressions. The ten output equations are then literal specializations of the supplied exact edge equation.

A `PhaseFacts` bundle contains precisely the 45 scalar conditions for one phase: ten threshold equations; ten multiplicity equations; the center equation; three endpoint bounds; two positive-endpoint disjunctions; nine support implications; and ten output equations. Three bundles supply the 135 phase-specific premises of the compact raw theorem.

## Remaining global conditions

The other raw premises are direct casts of the three histogram widths, their thirty nonnegative multiplicities, their zero-count bounds, and the global width's nonnegativity. Function inequality is converted to a ten-coordinate disjunction by finite extensionality. Interior imbalance is the same four-coordinate disjunction. On the classification side, the three zero-nine assumptions are direct casts as well.

The exclusion theorem says that these conditions cannot coexist with failure of the explicit A/B/C family predicate. `KnownFamily.lean` reconstructs natural parameters from that predicate. For A, choose `a = h 1`, `b = h 3 - 1`, `c = h 4 - 2`; for B choose `a = h 2 - 2`, `b = h 3 - 1`, `c = h 1`; for C choose `a = h 4 - 1`, `b = h 3 - 1`, `c = h 2 - 2`. The predicate includes exactly the lower bounds needed for these natural subtractions.

The conditional theorem in `ConditionalClassifyAdapter.lean` takes the complete raw arithmetic statement as an explicit argument. It has no admitted proof or newly assumed axiom. This separates verification of the source-level bridge from the still-open task of kernel-proving the arithmetic statement. Its conclusion is exactly the recovered classification leaf's natural-number family witness.

## Submission plan and size

The recovered full proof's exceptional-only `H2Release` dependency closure is 30,454,788 source bytes across 1,388 modules. The registered proof has no size exemption, so flattening that archive is unsuitable. The compact raw no-nine and classification drafts are approximately 38 KB each; the shared adapter is approximately 39 KB, the natural-family helper 4.4 KB, and the recovered bridge 28.4 KB. A closed single-file proof assembled from the compact parts should remain below the existing 512 KiB limit. The limit and checker are unchanged.

No publication marker should be generated for this coverage target until the complete assembled proof receives the original official checker's accepted verdict. The separately accepted infinite-family realization proof is already in the publisher intake; its acceptance does not establish coverage or the full root recurrence.
