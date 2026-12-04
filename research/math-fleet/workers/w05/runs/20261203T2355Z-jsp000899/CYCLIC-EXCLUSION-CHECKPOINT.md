# Checkpoint 17: all thirteen-endpoint cycles excluded

**The original JSP-000899 / Erdos1082.erdos_1082.parts.i remains open in this work. The full eighteen-site case also remains open.** This checkpoint saves completed partial mathematical proofs, independent audits and exact checker receipts. It does not claim a full-target Lean proof, prize submission, upstream solution PR, merge, acceptance or payment.

## A cyclic diameter graph now has at most twelve endpoints

Assume eighteen planar sites, no three collinear, and only eight positive global distances. The prior endpoint cap was thirteen. The [complete cyclic exclusion](resume_20261204/matching_rigidity/thirteen_forest_only.md) now proves that if exactly thirteen sites are diameter endpoints, their diameter graph must be a forest. Equivalently, any cyclic diameter graph in such a candidate has at most twelve endpoints.

The proof closes every cycle-and-leaf shape left by checkpoint16. The [ternary and Laurent screen](resume_20261204/matching_rigidity/thirteen_leaf_orders.md) excludes the remaining seven- and nine-cycles and most eleven-cycle shapes. The [rank-four argument](resume_20261204/matching_rigidity/thirteen_rank_four.md) rules out the two shapes whose boundary sides can use the fourth distance: its only two words force twelve cocircular points. The final eleven-cycle has two leaves whose parents are separated by five core hull steps. Its48 possible words give50 two-step rank assignments and28 equality-system/count pairs.

The last28 systems are excluded by outward-rounded interval arithmetic. All physical angle triples satisfy a linear sum and lie in the initial closed rectangle; sine and cosine bounds use certified Machin and Taylor enclosures. Every retained box is split and no depth-cutoff box remains undecided. The primary checker visits886 boxes. An independently written exact-fraction checker instead uses an expanded six-cosine expression and rejects the same28 systems in804 boxes.

Root read the proofs and implementations, replayed the Laurent screen, rank-four screen, independent enumeration checker, and both final interval checkers, and matched their outputs byte for byte. The [root receipt](resume_20261204/review/thirteen_forest_root_replay.json) records all five successful exits and source hashes. [Root mathematical review](resume_20261204/review/thirteen_forest_root_review.md) · [Independent final audit](resume_20261204/concurrent_review/thirteen_forest_only_audit.md) · [Independent earlier-stage audit](resume_20261204/concurrent_review/thirteen_leaf_orders_audit.md).

The remaining configurations include thirteen-endpoint forests and all allowable smaller endpoint counts. The previously proved diameter vertex-cover bound of six still gives a twelve-site core with at most seven distances. None of these necessary conditions is asserted to exclude all eighteen-site candidates.

## Removing dyadic conductor factors from CM-unit counterexamples

The [parallel-or-perpendicular theorem](resume_20261204/global_forcing/parallel_perpendicular_descent.md) is a geometric rigidity statement independent of units. Consider two labeled configurations of at least eighteen sites, the first in general position, with each corresponding connecting line parallel or perpendicular. Either one similarity with a real or purely imaginary scalar takes all original sites to their partners, or at least n-1 original sites lie on one circle. The latter alternative satisfies the desired global distance bound.

The proof includes the elementary Ramsey bound R(4,4)<=18. A maximally agreeing similarity supplies at least four fixed anchors. Each moving point and its image define a diameter circle containing all but at most one anchor. Five anchors force one common circle. Four nonconcyclic anchors allow at most three movers for each omitted anchor, hence at most sixteen sites. The center-of-circle exception is counted by maximality of the alternative map z to 2a-z, including the fixed anchor a itself.

For a normalized CM-unit configuration with doubled directions in the Mth roots of unity and 4 dividing M, the automorphism zeta_M to -zeta_M changes every doubled direction by a sign. Its transformed configuration satisfies the rigidity hypothesis. If the global distance target failed, the similarity branch would fix0 and1, hence be the identity. Every coordinate and inverse difference then descends to Q(zeta_(M/2)). Repetition removes the dyadic conductor. This proves the target for every CM-unit configuration whose conductor has at most one odd prime divisor, for arbitrary prime exponents and arbitrary dyadic part. The earlier finite-cardinality theorem handles n<=17.

[Independent audit](resume_20261204/concurrent_review/parallel_perpendicular_audit.md) · [Root arithmetic review](resume_20261204/review/cm_extensions_root_review.md). Arbitrary squared-distance palettes and CM-unit conductors with multiple odd prime divisors are not all covered.

## Two further CM direction restrictions

The [quotient-block theorem](resume_20261204/global_forcing/cm_direction_blocks.md) colors directions modulo a prime-power subgroup of index m. The unit triangle lemma makes each quotient color a disjoint union of cliques. Either every site descends to a prime-power cyclotomic field and has at most two equal-length neighbors, or n<=(m-1)^2. This is a direction-color argument, not a bound on the positive distance colors.

The [residual-slope theorem](resume_20261204/global_forcing/cm_residue_slopes.md) improves the alternative to n<=m+2 when M=m p^a, gcd(m,p)=1 and p>m. Its auxiliary finite-field lemma uses Vandermonde column spaces and minors to force preservation of all four-point cross ratios, hence one fractional linear map. A root-of-unity coset bound makes this map affine. Reducing both the original sites and their conjugates at any prime over p then forces descent to the p-primary direction subgroup. It needs no conjugation-stability of the chosen prime. In particular m<=15 gives the full global target for this family by the finite theorem through seventeen. The small-characteristic obstruction is recorded explicitly.

[Independent combined audit](resume_20261204/concurrent_review/cm_blocks_and_slopes_audit.md).

## Two failed generalizations now have exact countermodels

The [quadratic five-site examples](resume_20261204/concurrent_review/nonseparating_quadratic_quintuples.md) have rational squared distances in the D=7 and D=11 planes. Their isosceles-base graphs are connected, so no common nontrivial partition separates all equal-distance targets pinwise. This blocks a proposed extension of the ramified-two induction to both split and inert dyadic cases. Each example has six global distances and satisfies the original target.

The [six-site CM-unit example](resume_20261204/global_forcing/cm_overfull_color.md) has nine unit edges. Thus a unit color can have more than n edges, even though the example satisfies the target with seven distances. Two other palette values sum to four, preventing any unital real specialization from making the unit color1 a positive maximum. The preceding extremal-color criterion therefore cannot simply be applied to every color of every CM-unit configuration.

The [independent root checker](resume_20261204/review/verify_arithmetic_barriers.py) verifies every norm, every general-position determinant, connectivity, the cyclotomic unit resultants and the exact distance palette. [Exact output](resume_20261204/review/arithmetic_barriers_exact_output.json).

## Continuing toward the original target

The seven partial Lean sources and successful receipts from earlier checkpoints are unchanged. These new proofs are ordinary mathematics plus exact Python algebra and interval checks; the full eighteen-site geometry is not formally proved. The original target remains unsolved and is not ready for a Justin solution submission. The catalog and submission-rule findings in checkpoint16 remain the latest external audit; no fixed historical cash bounty was listed.

Work continues on the forest configurations, stronger conductor descent, and a genuinely unrestricted palette argument. W05 worker generation17 and exact operations target generation2 remain live under the same run ID. All new artifacts are saved on the assigned research branch, preserving other sessions' ownership.
