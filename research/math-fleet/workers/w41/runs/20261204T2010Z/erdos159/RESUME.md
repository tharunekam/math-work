# Resume the exact Erdős 159 investigation

## Truthful task state

The active problem is `Erdos159.erdos_159`, on worker branch
`tharunekam/math-work:research/math-fleet/w41`. The exact root is **unproved**.
`proofs/Erdos159.erdos_159.lean` still contains one `sorry`. There is no ready
submission, official root-checker acceptance, root PR, or root merge.

Continue from the latest remote `STATE.json`, `CLAIM.json`, and this run
directory. Read the fleet guide and fresh ownership registries first. The
registry task key is `lefttosolve:Erdos159.erdos_159`. Acquire ownership with
the unmodified compare-and-swap planner before mutations; a previous run's
checkpoint or expired lease does not authorize overwriting a live new owner.
Keep all other workers' entries and branches untouched.

## Current packing result and remaining problem

Source `6c4057e2bdff4495e21621f799c329a272404f10` passed the pinned Lean 4.33.1 suite. All 39 source modules compiled, all 39 signature and axiom guards passed, and the 176 declarations used only the standard axioms allowed by the checker. All 91 recorded commands exited zero. The archive contains the input sources, command lines, compiler output and a manifest covering 268 entries. Mathlib was pinned to `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

For every finite four-cycle-free graph, the verified packing theorem gives pairwise vertex-disjoint pentagons and an induced pentagon-free remainder R. If a bounds the graph's independence number, then |V| = 5k + |R| and |R| ≤ a(⌊√(2a−1)⌋+2), where k is the number of packed pentagons. Both packing declarations and five deletion or extension declarations are included. The unrestricted fixed-exponent bound still requires control of k.

The original archive and receipt were committed at `ae7f25c473828b527bb235c673f10f6b5f5733fa`. Receipt SHA-256 is `3ab7b0ac17abd66057aa735067b6e55a69c537682e5c68ed2e90a512ab4da25e` and archive SHA-256 is `1db8e7ee90853a147ef4213ce8d8cbfb7e24b77eeb757b273a2e1f17fac888b6`. [Checker run](https://github.com/tharunekam/math-work/actions/runs/47485241573) · [Receipt](https://github.com/tharunekam/math-work/blob/ae7f25c473828b527bb235c673f10f6b5f5733fa/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/verification/attempt-24/receipt.json)

The maximum packing can leave the independence number unchanged. The proof and finite examples are in `research/pentagon-packing-independence-loss.md`. The hand proof in `research/pentagon_spectral_rank_entropy.md` sharpens the count of low-support vertices relative to every maximum independent set. Its hypotheses still allow growing ranks in the remaining regime. The associated finite checker ran on all 8,597 labeled four-cycle-free graphs of orders one through six. These results identify two specific obstacles to a root proof.

## Earlier 37-module verification

Source `f17d19035a0fc6f2aa3b891df18136b3aafc7051` passed all 37 module compilations and 37 independent guards. All 169 requested axiom reports were present, using only propext, Classical.choice and Quot.sound. Every recorded command exited zero. Module compiler output and stderr were empty. The guards had no warnings. The verified run used Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The exact distance-two sphere has maximum degree one in every graph with neither a four-cycle nor a five-cycle. Triangles are allowed. For independence number a the verified bounds are |V| ≤ a(2+⌊√(2a−1)⌋) and |V|² ≤ 16a³. The earlier triangle-free constant and both exact canonical Ramsey equivalences are included in this run.

The original archive, checker input and output, and SHA-256 manifest are in `verification/attempt-22/original-artifact.zip`. Receipt SHA-256 `f0e9cb21d3a13b405c90e1892b1e8fc4735885b53e53386c86a5dca897cffa6f`. Archive SHA-256 `78b4e527575dd65da8d7d00f17d858430d3093146e711a94a6e1a18e26d58793`. [GitHub Actions](https://github.com/tharunekam/math-work/actions/runs/47469214524).

The full Ramsey power bound still has one proof placeholder. The unbounded-pentagon case remains. Read `research/four-cycle-free-pentagon-hierarchy.md`, `research/opposite_density_review.md`, and `research/opposite-label-sampling.md` alongside the mixed-support work below. The hierarchy and density calculations are pen-and-paper results with finite checks.

For the main open step, read `research/internally-supported-pentagon-edges.md`. A uniform subquadratic bound on the largest minimum pentagon load in an edge subgraph would imply a fixed order saving. A near-quadratic graph would have a spanning, internally supported, high-chromatic subgraph on a near-quadratic induced vertex set. Independence may increase on deleting edges. `research/spanning-pentagon-factor.md` explains why the mere existence of a spanning pentagon factor, including one with low-load factor edges, does not resolve this regime. `research/multilayer_sampling_rescue.md` gives the exact formula for recovering side labels after random local minima. `research/logarithmic-pentagon-hierarchy.md` connects the bounded-depth estimates with the classical unrestricted logarithmic bound.

## What the mathematics now reduces to

Write J for the roots of I with private neighbors, Z for the rest, j=|J|,
z=|Z|, a=|I|. In a minimum counterexample to n≤C a^p with 3/2<p<2 and
C a^(p−3/2)≥12, more than (C/4)j a^(p−1) mixed outside vertices must have
support size between three and 1+(4/C)a^(2−p) (strict upper cutoff).
Their abundance has not been ruled out. The exponent claimed in the
canonical theorem does not follow from the results here.

1. `research/expansion-exchanges.md` and its independent review derive
   the residual recurrence, the cutoff, the boundary inequalities for a
   neutral exchange, and a sharp critical-witness displacement threshold.
   `research/criticality.md` and `research/frozen-critical.md` list the
   conditions under which the criticality reductions are valid.
2. `research/lex-private.md` and `research/lex-two-support.md` give the
   private exchange counts with one selected representative per positive
   root. In the weighted exact-two inequality, M has one positive and one
   zero root; A has two positive roots; all counted vertices must satisfy
   the specified avoidance conditions.
3. `research/simultaneous-positive-swaps.md` uses an independent collection
   of representatives to swap several roots. It bounds eligible one-zero
   vertices by twice the actual number of lost roots. `witness-hit-obstruction.md`
   explains why any single neutral-exchange boundary may miss the
   moderately supported family completely.
4. `research/asymmetric-exchange-barrier.md` constructs incidence graphs
   which meet extensive local exchange and expansion constraints but
   have a larger independent point side. The designated I in this
   construction is not maximum. Use the global maximum condition, or the
   full minimum-counterexample constraints, for any proposed next step.

5. `research/private-degree-obstruction.md` proves a pointwise bound on
   low-degree neighbors of a positive root. The independent review and two
   exact certificate implementations cover all 285 critical edges in
   three specified examples. No general sublinear degree estimate follows.
6. `research/all-critical-witness-coverage.md` counts membership in maximum
   sets over every critical edge, identifies the residual K2 or K3 of a
   critical witness, and specifies the old-support occupancy term that
   obstructs an unconditional coverage bound. A connected 10-vertex graph
   and a girth-nine family show that outside witnesses can all miss a mixed
   vertex. Their low minimum degree excludes them from the hard regime.

7. `research/nested-residual-private.md` gives an exact exchange identity:
   each positive root in any residual maximum set requires an entire old
   one-positive row to be covered. Distinct rows can be covered by the same
   inserted vertex. A three-root substitution creates no new positive
   root among its three inserted vertices.
8. `research/global-mixed-hall.md` matches every member of an independent
   mixed family into an adjacent old root after protecting a selectable
   set of private representatives. Two separate terms for touched and
   conflicting representatives are necessary.

9. `research/heterogeneous-anchor-thinning.md` is the latest general
   counting argument. Unequal per-root sampling and independent per-vertex
   thinning handle every zero-support size up to D at once. Inequality
   (5) gives a lower weighted support threshold on the same family on
   which H2 supplies an upper cutoff; (6) is the benefit from reinserting
   protected private representatives. Read both before attempting another
   uniform-support bound. A growing cutoff still permits the hard family.

Prioritize the full global maximum condition on mixed vertices with growing
support and the quantitative cost of hitting them across actual critical
witnesses or residual maximum sets. A family beaten by a much larger
independent set only obstructs the specific local rules it satisfies.
Avoid re-running failed compiler revisions and finite searches without a
new hypothesis or a specific diagnostic. The full source and failed
receipts are kept for exactly this purpose.

## Execution and publishing

The scratch machine could not hold a full Lean/Mathlib runtime. The existing
workflow `.github/workflows/w41-erdos159-helpers.yml` supplies the exact pinned
runtime in math-work Actions. For a real source change, update the explicit
source hashes, compile/audit lists, declaration reports, and workflow paths
as needed. Preserve failed as well as successful original receipts. A helper
check is separate from the canonical `tools/check.sh` root gate.

All durable worker commits so far were made through GitHub tree/commit/ref
APIs with expected-head checks. The scratch `math-work` checkout may still
be on main with local worker files untracked; do not infer that remote
progress is absent, and do not clean or reset shared files. Fetch the exact
latest worker branch before creating an isolated checkout for further work.

The site initially issued a lease, but its heartbeat POST was later blocked
with HTTP 403 edge code 1010. Fleet registry ownership was maintained. Do not
publish the private site token or bypass the blocked endpoint. Use the
authorized Brave browser for live status and perform fresh exact-target
claim/PR exclusion checks before further submission work.

Only a complete, unchanged root statement with zero placeholders and an
actual clean official checker receipt may proceed to a clean upstream PR.
The user authorized that workflow, including periodic substantive pushes
and the exact READY_FOR_PUBLISH fallback when writes are unavailable. Do not
label this research packet ready merely because its helpers pass.


## 2026-12-04 23:43 UTC continuation
Read `research/joint-thinning-density.md` and `research/critical-surplus-lifts.md`. These new hand proofs couple density and representative reinsertion exactly and characterize residual critical witnesses by tight positive-surplus lifts. Root remains unproved; new proofs not Lean-verified. Exact finite replay is next, then use the full expansion and primary-score constraints to attack growing supports.
