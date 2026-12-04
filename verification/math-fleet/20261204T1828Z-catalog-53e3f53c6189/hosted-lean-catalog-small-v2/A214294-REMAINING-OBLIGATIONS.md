# A214294 obligations after the northwest catalog

This review follows the pinned official statement and the durable 35-by-35 packing roadmap. It does not claim a new full-target result or a new solver outcome.

## Final mathematical goal

The official formula predicts 242 tiles at n = 35. The accepted Geometry35 source already proves that excluding every legal exact-fifteen-hole packing is sufficient to refute the official all-n statement. An arbitrary packing of at least 242 tiles has a 242-tile subpacking, so no separate construction of a 241-tile packing is required for this disproof. See [Geometry35](https://github.com/tharunekam/math-work/blob/4be39f300d5033d142949f2a61138cf6f0635900/verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v12/derived/Geometry35.lean).

## What the new ten-theorem module adds

The saved catalog input already has a cap of three holes and four exact two-hole blockers as well as 658 triple blockers. The prior suffix theorem specialized to exactly three holes. CornerSmallCatalogReview derives its semantics under a cap of three and absence from both finite pattern families. With the same explicit physical-prefix and catalog-refutation premises, it proves classification among all 662 patterns and then at least two holes in every corner. It assumes no symmetry of the original packing.

This new source is prepared and statically reviewed. It is not counted as kernel checked until the exact hosted request and artifact have passed. Launch is gated on independent acceptance of repaired composition revision 3, immutable manifest 93482d0aa69c05c4a2f7d1b3ad7c5fa57232c657.

## Remaining mathematical obligations

| Layer | Existing bridge | Remaining obligation |
|---|---|---|
| Corner catalog | Exact saved suffix and conditional composition | Complete all 53,840 physical prefix rows and the exact 56,519-row catalog refutation. Separate agents own these. |
| Budget admissibility | PhysicalBudgetNormalization35Review transforms a legal packing into one of 40 cases when Admissible is given | Adjacent corner sums at least five, total corner sum at least twelve, and the geometric upper bound on corner totals. The new small-catalog module supplies only the four individual lower bounds. |
| Northwest representative choice | PatternNormalization35Review physically chooses one of 329 transpose representatives once catalog membership is known | Feed the catalog conclusion into this existing normalization, then bind actual representative flags and all four regional patterns to the main CNF. |
| C3333X3 finite case | Exact external 18,642-variable, 352,737-clause contradiction and conditional Lean infrastructure | Complete its physical model with the actual counter/signed/network clauses; derive all retained strengthening prerequisites in Lean; check the concrete main refutation. The small catalog refutation is a different input. |
| Other budgets | Exact enumeration has 207 directed budgets and 40 D4 orbits | C3333X3 is one orbit; 39 other orbits, containing 206 directed budgets, still need a complete refutation in the reviewed roadmap. |
| Full target | Geometry35.disproof_of_exact_hole_refutation | Assemble the unrestricted exact-fifteen-hole result, run the unchanged official checker, then hand off the accepted proof and verdict for publication. |

The durable C3333 review distinguishes 1,029 direct-propagation strengthening clauses from 1,020 clauses needing separate derivations, and preserves 190 local certificates plus finite component and resolution-chain audits. External acceptance of those artifacts does not itself supply their Lean semantic connection. See [verified scope](https://github.com/tharunekam/math-work/blob/4be39f300d5033d142949f2a61138cf6f0635900/verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/VERIFIED-RESULTS.md), [C3333 handoff](https://github.com/tharunekam/math-work/blob/4be39f300d5033d142949f2a61138cf6f0635900/verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/README.md), [mathematics roadmap](https://github.com/tharunekam/math-work/blob/d29d7f9d190fbd19a99c676c38194ee0cb184cfe/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/MATHEMATICS.md), and [conditional physical normalization](https://github.com/tharunekam/math-work/blob/4be39f300d5033d142949f2a61138cf6f0635900/verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v12/derived/PhysicalBudgetNormalization35Review.lean).

## Shortest concrete follow-through

After the pending catalog checks pass, instantiate the small-catalog classification and the existing 329-representative normalizer. In parallel, connect the adjacent-corner and total-corner lower-bound certificates so that the 40-case reduction no longer needs Admissible as an unproved physical premise. The remaining 39 cases cannot be inferred from C3333 or from catalog completeness.
