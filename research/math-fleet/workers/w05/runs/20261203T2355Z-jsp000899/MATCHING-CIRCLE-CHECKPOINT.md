# Checkpoint 12: populated circles and diameter matchings

**Original target JSP-000899 / Erdos1082.erdos_1082.parts.i is still unsolved.** This checkpoint contains completed and independently reviewed ordinary mathematical results. It contains no new original-target Lean acceptance, prize registration, solution PR, upstream merge or award. The five prior Lean helpers retain exactly their earlier checked scopes.

## A circle containing many of the sites

If a planar set has at most d≥6 positive distances, contains k points on one circle, and has a point off that circle and its center, then

    3k ≤ 4d+2.

If the circle sample contains an antipodal pair, the stronger bound is

    3k ≤ 4d.

The local statement needs no general-position assumption. The [complete proof](resume_20261204/concurrent_review/populated_circle.md) starts with an elementary angular small-difference argument: exceeding the claimed threshold forces the sample into a finite cyclic grid and forces it to determine every grid chord. A repeated spoke puts the off-circle point on a half-step axis. Its spoke spectrum must overlap the old chord spectrum too often. For d≥36, the published Beukers–Smyth bound on roots of unity of an explicit Laurent polynomial gives a contradiction.

For 6≤d≤35, all relevant possibilities are excluded by an exact split-prime certificate. The proof explicitly justifies the field map, nonzero denominators, distinct traces and the exceptional residues 0,1,−1; omitting those explanations would make a modular scan insufficient. The author's [Python certificate](resume_20261204/concurrent_review/circle_grid_bound.py) and [full output](resume_20261204/concurrent_review/circle_grid_bound.json) are independently verified by a different [C++ program](resume_20261204/review/circle_direct.cpp) that directly tests every radius, rather than enumerating quadratic roots. Both compile and execution exit zero. All 69 grid orders 3 through71 and all5,730 threshold triples pass with at least one unit of margin. [Exact receipt](resume_20261204/review/circle_direct_receipt.json) · [Independent mathematical review](resume_20261204/review/circle_and_concurrent_review.md)

For a hypothetical no-three-collinear counterexample with n=2d+2, the circle-only and circle-plus-center exceptions are separately impossible. Thus every circle has at most floor((2n−2)/3) sites, or floor((2n−4)/3) if its sample contains antipodes. In particular, any collection of diameters with a common midpoint has at most floor(2d/3) members. This does not force an arbitrary configuration to contain enough circular sites to trigger the obstruction.

## A diameter matching with one spare distance

Suppose the diameter graph is a k-edge matching with other vertices isolated, k≥12. If its endpoints use at most k+1 distances, all its diameter segments have a common midpoint. Equivalently, two distinct midpoints force at least k+2 distances. The [proof](resume_20261204/matching_rigidity/near_saturation.md) and [independent review](resume_20261204/matching_rigidity/root_review.md) are self-contained elementary geometry.

Every ordered endpoint chord has one of two possible ranks in the palette. If a long chord has the lower rank, a regular arc appears; its virtual rotation sites and perpendicular bisectors force the remaining endpoints onto the same circle. Otherwise adjacent diameter pairs are isosceles trapezoids with a fixed base product. Their side directions turn uniformly. The only alternative to a regular polygon is an alternating-side polygon, whose actual distance count exceeds the budget. An elementary small-doubling argument then rules out a nonantipodal cyclic matching of this size.

The [earlier concurrent-midpoint proposal](resume_20261204/scheduled_matching_argument.md) has now been written and independently checked as an [elementary theorem](resume_20261204/concurrent_review/concurrent_extremal.md). In n=2d+2 with d≥6, a diameter matching of d−1 edges cannot have a common midpoint. Together with the new theorem, this excludes such near-maximal matchings for d≥13. The populated-circle result strengthens the concurrent bound further. Smaller matchings, larger spare palettes and short nonregular odd cycles remain live obligations.

## Continuity and publication

The [fresh source and ownership audit](resume_20261204/source_and_ownership_audit.md) records the exact identity, local Brave check, prior rejected statement-mismatch PR, applicable Justin process and current W05 ownership. The imported operations alias remains one task, not a second claim or a Left to Solve publication authorization. The worker branch is protected by its own generation17 lease; exact target ownership is operations generation2.

Three disjoint research lanes continue: lower-threshold and arbitrary-slack diameter geometry, refinement of the circle obstruction, and a global algebraic-distance argument. Their unfinished work is excluded from this checkpoint's proved statements. No second prize problem has been selected. The next step is to establish a global forcing theorem or exact counterexample, retaining all original hypotheses, then perform full verification and submit through the correct source-specific process.
