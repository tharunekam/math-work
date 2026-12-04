# MO 489584: independent continuation

## Exact target and current status

Target: `mo-489584`, declaration `OMA.S_mo_489584.main`.
Original question: https://mathoverflow.net/questions/489584
Research claim: https://github.com/tharunekam/math-work/issues/62

The full theorem is **not solved**. There is no root proof file, root-checker
acceptance, upstream submission or merge for this target from this run. The
problem has no listed cash prize. Points are not a cash reward.

The target says that a set of positive denominations with successor ratio at
most two, unbounded successor gaps, and a unique shortest multiset payment at
every positive integer consists exactly of the powers of two.

## Authorization and coordination

The user explicitly retired the former ten-lane/shard restrictions for this run.
This work uses branch `research/independent/ad14137b6ce1-20261204`; it does not
take over another worker's branch or edit another session's files.

The detailed public brief exposed earlier work by this same owner's w05 session.
Fresh `math-fleet-control` CONTROL revision 1591, updated 2026-12-04 00:23:25 UTC,
showed w05 actively leased to `JSP-000899`, while `mo-489584` had `lease: null`
and `publish_intent: null`. We therefore continue its dormant frontier, with
credit and source hashes, rather than repeat its finite searches. The public
issue was updated after this discovery. Actual exact-target ownership still
matters even though the old lane limit does not.

The site's exact-claim request returned HTTP 403 / error 1010 at 00:45 UTC.
No desk lease was obtained or claimed. The independent GitHub issue is the
public coordination record. We did not repeatedly retry the blocked endpoint.

## Reused frontier

Immutable prior checkpoint:
`0c85459471dfc82f508c9618e60c389e7eba0c18` in `tharunekam/math-work`.
Its two directories are:

- `research/math-fleet/workers/w05/runs/20261203-254f0766-mo489584/`
- `research/math-fleet/workers/w05/runs/20261203-254f0766-brave-finish/`

The first contains the conditional classification, periodicity and residue
arguments, localization, squarefree augmentation, and explicit countermodels
to several insufficient local arguments. The second contains the checked
predecessor-ceiling, rank-step, failed-mask and large-marker sources, and the
paper/executable corridor bounds. `archive/source-preservation.json` identifies
the recovered Lean bytes and their published hashes.

Earlier work already excludes every normalized odd first offset below 21139,
and supplies a sparse-ray cone of slope 7/64. Our initial finite-prefix search
was paused because it repeated weaker cases. No new exclusion is claimed from
that search. Prior contributors include the original question author JetfiRex,
statement author Sudharsan Rajendiran, the registered reduction authors, i-kacba,
and umbrelllllllllllllla. The latter's specifically noted r=4369 family is not
being duplicated here.

## Remaining implication

The archived checked classification says that the original positivity, growth
and uniqueness hypotheses force either the binary system or globally bounded
shortest length. The unresolved implication is:

> Globally bounded shortest length, under the other original hypotheses,
> forces bounded denomination gaps.

An eventual periodic rank profile and almost-everywhere statements do not
establish this implication. Neither do finite prefix exclusions or a conditional
Lean helper.

## Current disjoint work

- Root: global argument, independent mathematical review and integration.
- Algebra agent: global consequences of bounded rank and exact uniqueness;
  explicit counterexamples to proposed shortcuts.
- Combinatorics agent: uniform signed masks, ray construction, and the missing
  all-height corridor argument.
- Checker agent: source recovery, exact assumptions, and kernel checking of
  a reusable finite augmentation lemma.

`joins/uniform-quarter.frozen.md` proves a uniform signed-binary comparison with at most
floor(l/4)+2 terms on each side for an l-bit offset. It derives a corresponding
bounded-rank dyadic ray with at least B/2 of room. The leading coefficient 1/4
is sharp for this particular coding subproblem. The proof has been reviewed
independently and its finite arithmetic replayed; this is a paper result, not
a full root proof or Lean acceptance. Its actual ray step can reduce the
normalized dimension, so a quarter-height bound alone does not close the root.

`joins/ROOM_IMPROVEMENT.md` strengthens this construction to a full B of
room: the negative mask N is at most the original offset u. An independent
paper review and exact finite replay agree. The height-six corridor is now
complete as a paper theorem with all 25 finite gates replayed, initially for
dimensions at least nineteen with room below 0.882B. Further exact gates
extend height five to dimension fourteen and height six to dimension
seventeen with room below B.

`algebra/ONE_SIDED_BRIDGE.md` proves the first-offset bridge for all bit
lengths, conditional on the stated corridor bounds. Its finite automaton
and an independently implemented replay agree in both terminal-carry cases.
Only the longer competing payment needs protected prefixes.

`joins/DUAL_INDUCTION.md` is an independently audited all-height induction
initially conditional on a finite base through height 21,999. The independently
audited refinement in `joins/FINITE_STARTUP.md` reduces this to height 1,999
with a common room at most 0.98B. Its signed-digit pressure, finite carry,
and room estimates have exact integer checks. The finite base remains open.

The complete height-seven corridor now covers all dimensions s≥22 with
room at most 2582506491/2684354560 B, approximately 0.962059B. All 42 finite
stages, their prefix counts, and the inherited inputs were independently
replayed; see `joins/HEIGHT_SEVEN.md` and its exact receipt and integration
audit. `lower-tail/` provides further checked arithmetic improvements to
the lower-height inputs.

The height-eight and height-nine corridors are now also complete as paper
theorems with exact finite replays and independent integration audits.
Their maximum rooms are, respectively,
`265770766303/274877906944 B` (approximately 0.966869B) and
`8520460270559/8796093022208 B` (approximately 0.968665B).
See `joins/HEIGHT_EIGHT_NINE_AUDIT.md` and the two hash-bound receipts.
The newer independently audited joint budget in `algebra/JOINT_BUDGET.md`
reduced the conditional finite startup to heights through 1,209.
The later independently audited weighted endpoint bound and finite pressure
transient in `weighted-tail/TRANSIENT_STARTUP.md` reduce the sufficient
base to height 327. Their total possible higher-height room charge is
less than 0.018B. The 1024-step pressure coefficient is used only at
widths at least 1024; the new height/dimension guards establish that limit.

Heights ten through fifteen now have a complete, independently replayed
457-row ledger, `joins/sequential-startup-through-15.json`. Their initial
room bounds are all below 0.95B. The exact windows, prefix caps, lower
inputs, and the optional slope bridge are preserved with source hashes.
See `joins/SMALL_STARTUP_10_15.md`, the physical-window audit, and the
independent array replay of the 15/4 center bridge.

The remaining finite startup begins at height sixteen and ends at height
327, followed by complete Lean formalization and the official root check.
Exploratory tables beyond height fifteen are not counted as completed
until their chosen rows and dependencies pass a separate replay.

The scalar-tail programs in `joins/SCALAR_TAILS.md` count exact minimum
signed costs at 95 rational prices and cover the continuum of possible
maximizing prices by checked intervals. Their 93 rows are upper bounds,
not corridor proofs. Both the author's replay and an independent root
audit checked the arithmetic, including 512-bit histogram counts and
3,021 detector intervals. The finite-pressure audit independently
reproduced all 3,600 directed-rounding moments in the three certified
tables. These are inputs for the remaining finite startup, not proof of
that startup.

An exact signed-digit threshold theorem in
`algebra/EXACT_BALANCED_DUAL.md` has also passed independent paper review.
For integer budget m>=2, the balanced radius exceeds m exactly when the
maximum scalar price exceeds m. Neutral carry intervals split into
primitive rational-price blocks, closing the old equality case. Each
exceptional word has one upward crossing, giving a disjoint exact counter.
The frozen C++ and Python driver reproduced all 767 available small
reference rows, then computed 1,224 budget/width cells for budgets 15–32
and widths 60–127. These integer counts are inputs to the remaining
corridors; they do not alone establish the root.

## New checked finite-mask helper

Lean 4.33.1 accepted `IndependentCoins489584.augment_digit` and
`IndependentCoins489584.protect_mask` on 2026-12-04 at 01:26:15 UTC.
Both axiom reports are exactly `propext`, `Classical.choice`, and `Quot.sound`.
The exclusive-lock run exited 0 in 225.542 seconds. Source SHA-256:
`957caa7148c736f4dfa389bd226fa13d1a1f052c1bcd7a5889eab2b509bce198`.

The source, complete compiler log, and hash-bound receipt are in
`verifier/ProtectedCoinMasks.lean`, `verifier/kernel.log`, and
`verifier/kernel-receipt.json`. The theorem has an explicit hypothesis
excluding low-rank dyadic rays. Deriving that hypothesis from the original
problem still uses paper arguments and is not a root solution.
`verifier/GLOBAL_MASKS.md` separates these scopes. The registered declaration
matches the live brief and a hash-verified older checkout; byte binding at
the newer canonical commit remains outstanding.

## New checked separated-mask theorem

Lean 4.33.1 accepted
`IndependentCoins489584.Separated.exists_separated_longer` on
2026-12-04 at 02:05:57 UTC. Given a signed representation of a positive
integer below `2^L` by finite sets of dyadic exponents, at most `m` on each
side, it constructs disjoint masks within the same width and budget in
which a longer or tied side has no adjacent exponents. The source proves
the extremal choice, endpoint constraints, and both recoding cases.

The final check exited zero and used only `propext`, `Classical.choice`,
and `Quot.sound`. The source SHA-256 is
`38a7dd9befb6d49e5be00d36ec377597bf0592a41682297eb4d1aef9de27e5da`.
Both Lean modules, accepted compiler logs, and separate core/full receipts
are in `verifier/separated/`. `verifier/FORMAL_DEPENDENCIES.md` records the
remaining general Lean bridges. This checked signed-mask result is an
ingredient of the root proof, not a solution to the original problem.

## Verification and publication

The private verifier pins Lean 4.33.1, formal-conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Compile through the shared exclusive
runtime lock. Preserve exact source hashes, commands, full compiler logs, axiom
reports and verdicts. A development-module compilation is not an official root
checker receipt.

Before a root submission, refresh the exact statement and prerequisite on
`lefttosolve2/open-math-agents:main`, check for earlier exact filings, run the
unmodified official checker on the full target, and follow the current publisher
contract from a clean upstream-based branch. Record completion only when the
proof actually lands upstream.

The separate previously checked Nikoghosyan child proof remains under signed
receipt 14559: https://lefttosolve.com/r/14559 . Local Brave still displayed
`queued` during this run. Its local acceptance must not be reported as a merge,
and it must not be resubmitted merely because the queue has not advanced.
