# Checkpoint 14: the eighteen-site frontier and two new checked Lean sources

**The full original problem JSP-000899 / Erdos1082.erdos_1082.parts.i is still open in this work.** The eighteen-site case is also not yet fully excluded. No solution registration, original-target Lean acceptance, upstream solution PR, merge, award or payment is claimed. This checkpoint contains completed partial proofs, their exact computational evidence, and two precisely scoped Lean source checks.

## What an eighteen-site counterexample must now look like

The [eight-step theorem](resume_20261204/matching_rigidity/eight_step_chain.md) proves that an eighteen-site set in general position with only eight positive distances has at most fourteen diameter endpoints. Every endpoint reaches its first diameter neighbor within seven boundary steps in either direction. If there are fourteen endpoints, opposite indices are diametral and give a perfect matching of seven, possibly with extra diameter edges.

The geometric reduction starts from the independently sourced convex equality classification and the endpoint chain theorem. A saturated eight-step chain would force eight consecutive sites onto a uniformly spaced circle arc, with its seven chord lengths exactly the seven values below the diameter. Every diameter-isolated site's spokes must come from those seven values. The [exact rational-polynomial calculation](resume_20261204/matching_rigidity/eight_arc_pin.py) excludes every off-circle, noncentral pin in all294 axis and two-anchor assignments: every final polynomial gcd is constant. The remaining circular pins force a grid of order14 or15 with at least ten occupied sites. Checkpoint12's independently replayed grid certificates then rule out the necessary off-circle pin.

The author and root both replayed the script successfully. [Exact output](resume_20261204/matching_rigidity/eight_arc_pin.txt) · [Independent geometric audit](resume_20261204/concurrent_review/eight_step_chain_audit.md) · [Root proof and replay review](resume_20261204/review/eight_step_root_review.md)

A separate [triangle theorem](resume_20261204/matching_rigidity/triangle_nine_leaves.md) excludes a diameter triangle with three leaves at each parent: those twelve sites alone need at least nine distances. Its four-angle calculation exhausts twelve dihedral patterns by rational resultants and gcds; its three-angle calculation works exactly over Q(sqrt3). Both passed independent geometric review and root replay. [Audit](resume_20261204/concurrent_review/triangle_nine_leaves_audit.md) · [Root receipt](resume_20261204/review/triangle_root_replay.json)

The [odd-cycle window theorem](resume_20261204/matching_rigidity/cycle_windows.md) applies in every cardinality. For a(2h+1)-cycle with a_i attached leaves, every(h+1)-parent window obeys h+sum(a_i)≤d. Equality for h≥3 forces every strictly interior parent of that window to be leafless. [Independent audit](resume_20261204/concurrent_review/cycle_windows_audit.md)

These results do not exclude fourteen-endpoint graphs with additional diameter edges or all smaller endpoint graphs. The seven-site arc/four-isolate screen is active work beyond this checkpoint.

## Two additional Lean sources with limited scopes

[IntegerSpokeMinors.lean](resume_20261204/global_forcing/IntegerSpokeMinors.lean) proves the explicit integer left inverses, up to factor4, for the binary-profile and conic interpolation matrices, together with the alternating relation among the eight cube rows. Its checker exited0 with warnings as errors; all three declarations depend only on propext. [Checker](resume_20261204/global_forcing/check_integer.py) · [Receipt](resume_20261204/global_forcing/integer-checker-receipt.json)

[BinarySpokeProfiles.lean](resume_20261204/global_forcing/BinarySpokeProfiles.lean) proves over the reals that any seven of the eight binary profiles have linearly independent quadratic-feature columns; it also proves the six-node conic interpolation test and the exact three-pin squared-distance identity. Its checker exited0 in8.00 seconds, with warnings as errors and only propext, Classical.choice and Quot.sound. [Checker](resume_20261204/global_forcing/check_binary.py) · [Receipt](resume_20261204/global_forcing/binary-checker-receipt.json)

Both receipts pin Lean4.33.1, formal-conjectures commit9097e2f90e66d2f6244209cb1c07f7120d17ec53 and mathlib0df444a360eaa60ab8c11dca51a86af692955474. The run now preserves seven checked partial Lean source files in total. These prove neither the full global conjecture nor the entire eighteen-site reduction.

An additional independent root replay verified the integer source again, then timed out after60 seconds on the unchanged real source without a Lean error or axiom output. Its [complete receipt](resume_20261204/review/spoke_helpers_receipt.json) is preserved rather than reported as a pass. A longer reproduction is being investigated separately; the author's successful receipt remains unchanged.

## Arithmetic restrictions that apply to actual palettes

The [residue rank theorem](resume_20261204/global_forcing/modular_palette.md) says that if all normalized squared lengths can be mapped to k nonzero values in any residue field, there are at most(k+1)² sites. It reduces minors of the actual distance-polynomial matrix; it does not assume that the coordinates themselves reduce. In particular, a squared palette contained in a scaled integral-power progression of any positive rational ratio supports at most nine sites. The [totally positive extension](resume_20261204/global_forcing/totally_positive_ratio.md) gives the same bound for totally positive algebraic ratios. The transcendental case follows as well and permits the stronger elementary bound of three by specializing the ratio to1. [Root review](resume_20261204/review/residue_rank_root_review.md)

The [three-pin unit-equation theorem](resume_20261204/global_forcing/three_pin_multiplicative_rank.md) gives an explicit cardinality bound exponential in the multiplicative rank of the group generated by actual squared-distance ratios. Its key geometric fact is that the positive three-spoke surface contains no nonconstant monomial curve. This excludes bounded-rank families above an enormous explicit threshold, and leaves ranks growing with the number of sites.

For rational isosceles squared base-to-leg ratios, the [gcd criterion](resume_20261204/concurrent_review/rational_rotation_separator.md) exactly decides whether the previous rotation-ring separator applies. A [large ramified prime](resume_20261204/concurrent_review/large_ramified_prime.md) supplies a different sufficient condition via an integer tree determinant and hereditary midpoint cuts. Both have an additional [independent audit](resume_20261204/global_forcing/rotation_ramification_review.md).

Every hypothetical minimum counterexample also has full binary rank n−1 in its equal-length comparison matrix. For rational squared ratios this [parity theorem](resume_20261204/concurrent_review/parity_lattice_discriminant.md) bounds the primitive norm-lattice discriminant by explicit signed determinants, including conductor prime powers. It is a necessary condition, not a contradiction. [Root audit of all three arithmetic arguments](resume_20261204/review/arithmetic_root_review.md)

Finally, [successive trilateration](resume_20261204/global_forcing/bootstrap_generators.md) improves the earlier field compression: any linear-sized palette is rationally generated by O(n^(2/5)) actual values and is algebraic over O(n^(1/3)) actual values. [Audit](resume_20261204/concurrent_review/bootstrap_audit.md) · [Root review](resume_20261204/review/bootstrap_root_review.md). A real counterexample pattern has a real algebraic realization, so transcendence constraints alone cannot settle the original question.

## Continuing the original target

The three current lanes remain disjoint: exact fourteen-endpoint and shorter diameter geometry, independent review plus arithmetic forcing, and global palette constraints plus checker reproduction. No second target has been claimed. Operations generation2 owns the imported JSP-000899 task alias; worker-only W05 generation17 protects the research branch. Both leases are live and must be read fresh before another session resumes. The Justin mathematical and formal acceptance process remains gated on a complete original solution.
