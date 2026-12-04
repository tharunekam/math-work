# Current research frontier: all ranks and all residue periods

The root is still open. Three standalone Lean files are checked, with exact
receipts preserved. The finite-cube core below is now kernel checked. The density,
counting, analytic, and residue deductions remain paper arguments; the official
root checker has not accepted this target.

## Read these first

1. [All-rank bad links](research-coin/structural/ALL_RANK_BAD_LINKS.md) is the main
   new result. It supersedes the weighted route as the shortest proof of thinness.
2. [Logarithmic rank-two bound](research-coin/counterexamples/LOGARITHMIC_BAD_PARTNERS.md)
   gives a stronger local estimate at rank two, using Naslund-Sawin's published
   sunflower theorem and the original coin-difference bound.
3. [Disjoint signed collisions](research-coin/structural/DISJOINT_SIGNED_COLLISIONS.md)
   records a genuine remaining constraint in the rank-three case. Large exceptional
   representation fibers cannot be discarded merely because their totals are sparse.
4. [Literature audit](research-coin/structural/THIN_SIDON_LITERATURE.md) explains why
   neither critical growth nor generic uniqueness alone invokes a known impossibility
   theorem. Helm's exact B3 theorem does not automatically apply to this system.

## Main deduction

Let A_q be the amounts with shortest length at most q, for a rank below the typical
maximum in the relevant residue class. The previous w05 profile implies A_q has
upper Banach density zero. For an admissible signed offset u, define T_q(u) to be
the coins s with u+s nonnegative and in A_q.

All finite nonempty subset sums of T_q(u), shifted by u, remain in A_q. The new
finite-cube lemma strengthens this: testing subsets of size at most q+1 suffices
to control every subset at an arbitrary nonnegative base. Thus q+2 disjoint blocks
with the same positive sum d would let the same finite cube shift indefinitely
by d, putting an infinite arithmetic progression inside A_q. Repeated elementary
subset-sum pigeonholing bounds T_q(u) by a fixed power of log X in any interval of
length X, uniformly in its location and the signed offset.

Counting the first nonoptimal prefix now bounds all nonoptimal H-term words by
O_H(N(X)^(H-1) polylog X). It follows that N(X)=O_H(X^(1/H)), and the cumulative
ordered representation count is H! X + O_H(X^(1-1/H) polylog X). Karamata gives
N(X) asymptotic to (H!)^(1/H)/Gamma(1+1/H) times X^(1/H). The same argument applies
to scaled p-divisible coins at zero-class height H0 for an arbitrary period p.

The missing step is still a contradiction with global unique shortest payments
and the original growth and gap conditions. Attaining the displayed extremal
coefficient is not, by itself, a known contradiction. Keep this limit explicit.

## Ownership and verification

Active owner remains w10-20261204-mo489584, generation1. Latest verified heartbeat
0308fc23d33a8f10024f67c8245a02f00ddbe47b expires2026-12-04T06:04:37Z. Refresh live
agent-operations and legacy control before mutation; do not duplicate the parent.
The excluded public 4369*2^v family remains outside this lane.

MarkerTransport passed run47258756714, job144792663182. DenominationMates passed
run47261346007, job144801270387. Both use pinned Lean4.33.1 and only allowed axioms.
Their raw receipts, source bytes, logs, and dependency pins are adjacent to the
proofs. FiniteCube passed run47267460024, job144821493600, on its first run.
Both audited cube theorems use only propext, Classical.choice, and Quot.sound.
Its exact receipt and raw compiler output are in research-coin/finite-cube/receipt.
No official_checked or publisher-ready marker is warranted for these helpers.

The earlier support PR77 is merged. MO238755 is a separate official accepted proof
whose publication remains held by earlier upstream PR186865, last checked open
at04:43UTC. Keep that hold and avoid duplicate publication. The hourly continuation
recorded a failed run and was re-enabled at04:14UTC; do not claim an unobserved
successful background execution.

## Additional current reductions

[Exact residue lifts](research-coin/structural/EXACT_RESIDUE_LIFTS.md) distinguishes
modular length from ordinary total and derives containment of the unique minimal
exceptional word. It also reduces small residue-height cases to power-of-two
periods; check its stated threshold rather than assuming every period is binary.
[Primitive fiber force](research-coin/structural/PRIMITIVE_FIBER_FORCE.md) isolates
the remaining rank-three collision concentration. The rank-two bad-partner note
now includes infinite-set dissociation and a four-payment complement-cube bound.
These results do not yet exclude the required large exceptional fibers.
