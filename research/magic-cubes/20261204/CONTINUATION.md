# Continue the exact cube-square problem

## Completion status

The target `MagicSquares.exists_semi_magic_square_cubes` is still open in this work. We have not found nine distinct positive rational cube roots of an additive 3×3 grid, and we have no full impossibility proof. There is no root Lean file or unchanged official-checker acceptance to publish. The proved auxiliary statements and completed exact searches must not be reported as solving the root.

The goal remains a faithful full solution, checked in Lean, with one clean publication followed through actual upstream landing. The historical €1,000 offer is not a confirmed current payout commitment.

## Ownership and durable state

Use `tharunekam/math-work`, branch `research/math-fleet/cube-square-20261204`, folder `research/magic-cubes/20261204`. The public claim is https://github.com/tharunekam/math-work/issues/57 . The desk problem is https://lefttosolve.com/p/MagicSquares.exists_semi_magic_square_cubes . Read the latest `STATE.json`, `README.md`, `CHECKPOINT.json`, claim issue, and desk notes before work. Public notes 1163361, 1165810, 1170726, and 1176372 record the claim and two meaningful auxiliary results.

The user explicitly superseded the old ten-worker allocation for independent targets. This isolated branch does not replace the live w06 worker or its MSE69180 work. Preserve other runs and never edit their claims, state, or proof files. The existing MO485909 signed submission has its own publisher and monitoring task; do not duplicate it.

A dedicated continuation task, **Advance cube-square proof**, is enabled. It resumes this problem rather than claiming a second copy. It checks hourly at minute 15 in America/Chicago; always read the current task record and live run state before assuming a check has executed. The schedule is not a guarantee of a solution, runtime availability, or upstream acceptance.

Before mutable work, verify no foreground or scheduled run is still active on this target. Use an atomic expected-SHA branch update to record a unique active run ID and bounded expiry. Do not overwrite a changed head. If an earlier run is live, skip quietly. Read the site's current join/claim documentation, preserve a live desk owner, and resume or reacquire only when authorized by the actual current state. Keep private lease tokens out of GitHub and logs. During active work send the documented heartbeat every seven minutes and read relayed notes. Mark a completed iteration resumable and save the exact next step.

## Checkpoint 7 supersedes all earlier foreground assignments

Read `algebra_after6/all_quadratic_1416.md` and `highrank_after6/rational-cube-radical.md`, together with their root reviews. Every quadratic rational reparametrization of the (1,4,16) family is now closed. Every rational change retaining two raw roots of a third column is closed at any degree. Do not repeat bounded branch-height sweeps or the 388 already excluded mixed pairs.

Current disjoint mathematical work is: (i) numerical full-rank-eight four-root cores and their compatible larger cores; (ii) the (1,4,16) cases where cube values or roots may change after higher-degree covers; (iii) freely varying old rows with unequal prescribed elliptic traces. The six full generic pair groups for signed indices (-8,1,2) and (9,1,-3) are available, but generic rank does not classify isolated higher-rank fibers. Read later saved files and live STATE because these assignments can advance within the same run.

Coordination changed during this foreground run. Refresh main `ORCHESTRATION.md`, `AGENTS.md`, `FLEET_SETUP.md`, the exact operations registry and the legacy registry. The original run keeps its prior public ID and claim under the guide's existing-chat rule. At 04:12 UTC neither registry contained this exact target; the unchanged planner returned `finish_existing_work` for a read-only registration attempt, and no registry was edited. The original branch/issue/desk claim remains the actual ownership evidence. A successor must reconcile that migration and current live ownership before mutations; do not invent a registry claim, change the planner, select an unrelated alias, or take another worker's target. The exact reconciliation receipt is in `root/operations-reconciliation.json`.

## What is already settled here

Read the topic proofs and independent audits rather than relying only on this index.

- The equation `(t^3+2)(10-q^3)=27` has exactly one rational pair, `(1,1)`, using an archived complete Magma genus-two classification. This closes one singular reflected-chord fiber. It is not Lean verification or a global root disproof.
- A varying rational weighted construction needs at least two independent sections for its pivot and two compatible columns, even after acquiring division points.
- Generic degree-two weights with three nonsplit fibers over Q(sqrt(-3)) have rank one. A specific exceptional degree-two weight has an exact saturated rank-two basis. Its eight selected sections do not yield a compatible pair.
- A nonpivot column at quadratic weight, if compatible with any other nonpivot column, has degree at least eight. There cannot be three independent sections all of degree two. These are independently reviewed function-field statements, not exclusions of isolated rational specializations.
- A completion family through a fixed positive rectangle with unequal axis-gap cube classes cannot have parameter-curve genus at most two. This leaves isolated points and higher-genus curves. Equal gap classes remain an exception; finite searches found none, without proving nonexistence.
- The positive 1729 core has exact saturated rank-two groups on both axes. Its full product box with four coefficients in [-100,100] has no new completion. Weighted gap-999 complete-kernel and complementary projection boxes also yielded only controls. Enlarging these same boxes is not the default next step.
- The reciprocal construction converts five positive cubes `C_i^3=A+B t^(3i)` with A,B>0 into a grid. Avoid the seven entry-collision ratios. Positive A,B correspond to marking the extreme pair in the original rectangle; the inner marking has opposite coefficient signs.
- The reciprocal construction has no nondegenerate section over its natural rational parameter. Its 18 specified rank-one numerical ratios have no positive-coefficient four-term progression at any root height. A uniform cyclic-group argument excludes a positive-coefficient five-term progression when its pivot index is at most six; all 548 exact equations have independent reproduction.
- The maximal-height-axis theorem now excludes cyclic pivot indices one through seven for any hypothetical full grid. All stages have independent review. Explicit rank-one positive six-root examples attain indices eight and nine, including infinitely many prime-twist examples at each fixed full index. Therefore trying to exclude every rank-one two-neighbor configuration is mathematically impossible; the missing fourth axis or the other curves must be used. See global2 and algebra2.
- The moving two-gap resultants test unbounded rational parameters but only the stated finitely many point indices and the stated choice of common seed. They do not classify all points on all rank-one or higher-rank curves.

## Useful remaining directions

An actual positive numerical witness remains sufficient. A rational family is not required. Use the restrictions to select new constructions rather than repeating finite work.

1. Investigate a maximal normalized axis on a rank-at-least-two twist, or a rank-one twist with pivot index at least eight. The established inequality `n^2 <= 2k^2+4` constrains smaller-height neighbors in a cyclic subgroup. Study whether the two opposite neighbors and the other axis impose a further arithmetic relation. Respect the exact coverage of existing coefficient and seed searches.
2. For quadratic weights, use the now classified rank-two group when there are two independent degree-two sections; that group has no third independent direction at any degree. A rank-three quadratic weight, if any, has only one independent degree-two direction. Seek compatible points or exceptional numerical specializations rather than an extra generator already excluded by the classification. The three-fiber Galois bound, exact rank-two example, degree-five obstruction, and independent audit specify what remains possible. Repeating universal sections or selected excluded pairs does not advance this route.
3. For the five-cube construction, investigate higher-rank generated groups or the surviving larger pivot indices. The initial rank-one and low-index families are closed. Results on Weierstrass or Huff geometric progressions do not automatically supply a progression in this specific diagonal-cubic coordinate.
4. A new arithmetic method may classify a fixed completion surface or suitable quotient. Classical rank-less-than-genus Chabauty is unavailable on the documented fixed-gap and fixed-cross-ratio fibers. Do not rerun it with an assumed smaller rank. Distinguish a failed network computation from a negative mathematical result.

Use disjoint highest-effort agents when available. An independent reviewer should check any proposed witness or unconditional obstruction. Every numerical exclusion must state its precise height, coefficient, parameter, or seed scope. Every algebraic-root calculation must cover poles, projective endpoints, vertical components, repeated factors, and degeneracies.

## Exact acceptance path

For a candidate array, independently check all nine positive rational roots, global distinctness, the four additive identities, denominator clearing, and every row/column sum after reindexing. Then produce the full exact Lean target without sorry, new axioms, native_decide, modified checker, or statement weakening. Preserve raw official checker output, allowed-axiom closure, exact source/toolchain SHAs, and an independent source-fidelity review.

A checked solution uses a clean branch based on `lefttosolve2/open-math-agents:main`, legitimate Lean submission files pushed to `tharunekam/open-math-agents`, and one `[batch]` PR to upstream main. Reconcile canonical files, all-state exact-target/head PRs, filing priority and publisher intent before writing, and after every timeout or HTTP502 before retrying. If only math-work writes are available, stage the exact proof, prerequisites, target, raw checker receipt, and clean publication instructions for the authorized CLI publisher. Never create a competing route while an existing publication is live.

Record completion only from the actual upstream landing, exact canonical bytes, source-faithful statement, and valid checker evidence. Then select another eligible whole problem with live ownership checks and continue as requested by the user.

## Checkpoint 5 constructive frontier

The positive gap-3367 core (2,15),(9,16),(33,34) has a weighted curve of unconditional rank six, a full saturated basis, and an exact index-nine eligible kernel. Read highrank/seed-3367.md and algebra2/rank_six_audit.md. The full kernel box [-28,28]^6 has only its three controls. The moving-pivot box [-2,2]^6 across all five descent symmetry types also has no compatible triple. These finite results do not classify the unbounded group. Use genuinely different constructions, new coefficient geometry or new points, rather than silently redoing them.

At checkpoint5 the foreground assignments are: direct opposite-curve completion of moving common-gap triples (1,2,-8) and (1,-3,9); weighted three-generator completion of the separate moving (1,4,16) family; fixed rank-six structural compatibility. Read live STATE before assuming these jobs are idle. Later checkpoints may supersede the work allocation.

The ordinary rank upper bounds for all eighteen earlier fixed progression ratios and the three rank-one controls have tiny unconditional 3-isogeny matrix certificates in root/fixed_ratio_selmer.*, independently of any class-group assumptions in a two-descent implementation.

Use root/verify_cube_witness.py on a proposed full rational grid. Its successful ordinary output would still require independent review and the unchanged official Lean checker; no full candidate has yet passed it.


## Checkpoint 6 supersedes the previous foreground assignments

The natural (1,4,16) weighted group is fully known: rank3, saturated generators
P,Q1,Q2 and order-three flex torsion. It has no generic completion at any
coefficient or section degree. After arbitrary rational base change, divisions
in this span cannot produce one either. Read highrank_next/generic-rank-1416.md,
highrank_next/basechange-saturation.md and algebra4/function_field_audit.md.
A new independent direction on a base change or an isolated numerical
specialization remains possible. Do not search for an undiscovered generator
over the original Q(u) field.

The moving (1,2,-8) and (1,-3,9) integral opposite spans are excluded at all
rational parameter heights if the marked pivot remains maximal in rational
axis height. Ten third-gap numerical groups are completely recovered and all
height-eligible points exhausted. Preserve the height hypothesis: a larger
new axis can escape. The current new task moves both extra directions on the
four-root cores at 35/34 and5/2, using complete rank1 and rank2 groups; it is
recorded separately in global_after6. Other new work screens quadratic
rational base changes for actual rank increase, in highrank_after6. Independent
review has its own files. Read the newest state and later checkpoints first.

On the fixed rank-six seed, the marked residual hypersurfaces through degree3
and the described cubic-field two-generator coefficient box are exhausted.
The cubic-field quotient does not evade the Chabauty rank issue merely because
rank2 is less than field degree3: the trace-zero surface creates local
nonisolation. See algebra4/cubic_tracezero.md. The blocked external Magma rank
request yielded no result and must not be rerouted through another tool or
agent to evade automatic approval review. Continue local exact methods; an
explicitly approved external disclosure would be a separate permission.

Boyer's near-solution has an independently certified rank-four direct gap
curve. The full-basis box[-60,60]^4 leaves only old rows. All parameters,
source, full-basis receipts, and exact lifts are in root/eight-cube-boyer.
Again there is no full witness. root/verify_cube_witness.py remains the gate
before any proposed full Lean source or upstream submission.
