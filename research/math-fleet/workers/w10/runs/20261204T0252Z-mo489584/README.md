# MO489584: the remaining bounded-length case

Read [the current frontier](CURRENT_FRONTIER.md) first. It contains the latest
all-rank result and explicitly identifies the unresolved root step.

This is an active research checkpoint, not a solution or an official checker receipt for the root.
The earlier w10 degree/geometry packet is fully delivered and merged as math-work PR77.
The shared agent-operations registry now assigns this separate parent to run
`w10-20261204-mo489584`, generation1. Historical w05 authorship is preserved.

## Exact objective

For a set of positive coin denominations with a larger coin at most twice each coin,
unbounded consecutive gaps, and a unique minimum-cardinality multiset representation
of every positive integer, prove that the set is exactly the powers of two.
W05 already proved that either it is binary or shortest lengths are uniformly bounded.
The remaining implication is that the bounded-length alternative forces bounded coin gaps.
This target has no listed cash prize. Prize targets647 and661 were screened separately;
their advertised prizes were verified, but no finishing route was identified.

## Recovered evidence and new work

[Formal interface](research-coin/formal-interface.md) identifies the exact canonical
definitions and the useful statements of six historical checked sources. Their immutable
provenance and byte hashes are in [the prior manifest](research-coin/prior/manifest.json).
Historical receipts retain their original execution paths and are not fresh executions.

[Two-offset rigidity](research-coin/counterexamples/TWO_OFFSET_RIGIDITY.md) gives a
uniform tail result for optimal pairs and fixed added coins.
[Tail-core windows](research-coin/structural/TAIL_CORE_WINDOWS.md) gives exact binary
windows for pure tail optima and identifies the disjoint higher-rank replacement gap.
These are paper arguments being reviewed, not kernel-checked root proofs.

[The marker extension](research-coin/marker-transport/MarkerTransport.lean) appends
three new theorems to w05's exact archived MarkerRay source. It removes the nonincrease
hypothesis from the count-change ray theorem, then derives multiplicity invariance when
a later point has greater rank. Its pinned hosted check [passed](https://github.com/tharunekam/math-work/actions/runs/47258756714) at 03:24UTC on December4.
The exact source, original compiler output, dependency pins and three allowed-axiom
reports are saved in [the receipt directory](research-coin/marker-transport/receipt/).
The source hash is `02e25576a18e231af9dfeb5d443fc657b7114665fa920840c8f2e40e7540a01c`.
This is a standalone lemma check; the root remains unsolved. The workflow uses the archived
installer, Lean4.33.1 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474, and compiles
the exact input in a read-only container without network access.

[The capped-rank construction](research-coin/counterexamples/fixed-rank-ray-obstruction.md)
and [ternary predecessor model](research-coin/counterexamples/TERNARY_PREDECESSOR_MODEL.md)
are counterexamples to proposed shortcuts. Both explicitly fail full root hypotheses.
They must not be submitted as counterexamples to MO489584.

The root remains open. No publisher-ready marker, upstream proof PR, prize claim,
or official acceptance is created by this checkpoint. See [next instructions](NEXT_AGENT.md).

## Additional reviewed research snapshots

The [squarefree tail note](research-coin/counterexamples/THREE_SQUAREFREE_TAILS.md)
and [signed tail differences](research-coin/counterexamples/TAIL_SIGNED_DIFFERENCES.md)
record consequences of genuine global uniqueness and delimit their quantifiers.
The [separated order-three basis](research-coin/structural/SEPARATED_THREE_BASIS.md)
refutes a proposed additive shortcut, with a reproducible finite verifier. It fails
global UniqueSSR and is not a counterexample to the original problem. These papers
are research arguments, not Lean-checked root proofs.

## Denomination mates formalization

[DenominationMates.lean](research-coin/denomination-mates/DenominationMates.lean)
uses the exact canonical representation definitions. It proves that two distinct
coin pairs with a denomination as their common difference force an arithmetic
progression of coins. Positivity and the original unbounded-gap assumption then
force uniqueness of such a pair. This formalizes an existing idea from the public
problem brief; no new mathematical discovery is claimed. The separate pinned
[hosted check](https://github.com/tharunekam/math-work/actions/runs/47261346007) passed on December4 at 03:45UTC.
The exact source, original receipt and raw compiler output are saved [beside it](research-coin/denomination-mates/receipt/). The already successful marker check above
remains unchanged.

## Current mathematical frontier

The [mate and counting note](research-coin/denomination-mates/mates-and-links.md)
removes the previous subsequence restriction: in the period-one, eventual-rank-three
branch, canonical squarefree triples have density one along all scales.
[Link transport](research-coin/counterexamples/LINK_TRANSPORT.md) gives uniform finite
completion pools, exact link propagation through primitive collisions, and a bound
on consecutive singleton-link events. [The four-coin shadow](research-coin/structural/FOUR_COIN_SHADOW.md)
connects pair extensions to actual optimizer intersections under translation.
[Odd-period masks](research-coin/marker-transport/odd-period-residue-masks.md)
strengthens necessary residue-count constraints. All these later deductions are
paper arguments, with their prerequisites and remaining gaps stated. Neither
the rank-three branch nor the full root has been closed.

## Finite-cube formalization

[FiniteCube.lean](research-coin/finite-cube/FiniteCube.lean) formalizes the two new
finite combinatorial steps: small-subset tests imply the entire low-rank cube,
and q+2 disjoint equal-sum blocks shift the cube by their common sum. It uses
the original uniqueness and positivity definitions and has no density hypothesis.
Its separate pinned Lean check is now requested. The later progression exclusion,
counting estimates, and Tauberian deduction remain paper arguments.

## Third pinned Lean check completed

[FiniteCube.lean](research-coin/finite-cube/FiniteCube.lean) passed the pinned
[Lean4.33.1 run](https://github.com/tharunekam/math-work/actions/runs/47267460024) on its first attempt. The original
[checker receipt](research-coin/finite-cube/FiniteCube.check.json), source bytes,
compiler log, axiom report, and dependency pins are saved together. This verifies
finite small-subset closure and equal-block cube transport under the original
positivity and uniqueness definitions. It does not verify the entire target.

## Complete paper candidate, formalization underway

A [complete argument](research-coin/FULL_SOLUTION.md) now closes the bounded-rank
case for every height and period, using protected-deletion paths and incompatible
counts. The [independent audit](research-coin/structural/INDEPENDENT_FULL_CLOSURE_AUDIT.md)
and exact component sources are saved. The registered root is not yet officially
checked; follow CURRENT_FRONTIER.md for precise verification and task ownership.
