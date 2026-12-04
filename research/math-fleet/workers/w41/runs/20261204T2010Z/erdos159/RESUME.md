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

## Completed Lean milestone

Sixteen modules and their sixteen independent signature guards passed the
pinned runner at source commit
`e5959b660477a6e1849824c7e3b6cad879440277`, run `47424429086`:
https://github.com/tharunekam/math-work/actions/runs/47424429086

All sixty-three named axiom reports passed with only `propext`,
`Classical.choice`, and `Quot.sound`. Source compilation stdout/stderr and
guard stderr were empty. The original complete receipt is
`verification/attempt-10/receipt.json`, with SHA256
`768d73d9a98e698aa7e653acaa4ffdb78c60cfbe9483be86288b62fdb1b34f3e`.
Read `verification/VERIFIED_HELPERS.md` for precise scope and runtime pins.
There is no outstanding compiler failure in this source packet.

The strongest closed graph result is `all_private_card_sq_le_sixteen_cube`:
for finite C4-free G, maximum independent I, and a private neighbor for every
root of I, `|V|^2 <= 16*|I|^3`. Its existential-selector version retains the
same structural assumption. The proof identifies an actual representative
graph edge count, proves its cubic square bound, and combines it with the
private cover. This all-private assumption is not available in the root.

General checked tools include global exchanges, endpoint deletion, private
charging, finite uniform counting/averaging, the C4-free edge bound, and the
disjoint-trace coupling. Reuse these compiled results; do not rebuild or
rewrite them without a concrete mathematical or verification reason.

## New hand-proved results, not yet Lean formalized

Read these together with their independent reviews and exact process receipts:

1. `research/lex-private.md`: exact private-fiber updates under a private
   swap. A maximum set maximizing the number of positive private fibers
   satisfies `|Gain| <= |Loss|`, where a singleton that gains a simultaneous
   replacement is not a loss. This bounds mixed two-support vertices by a
   directed representative-edge budget. The combined arbitrary all-positive
   support bound is `|Q_J|+|M| <= s+3e`.
2. `research/lex-two-support.md`: for exactly two positive support roots,
   each far vertex excludes both orientations of its distinct representative
   edge from the actual loss budget. Thus
   `2*|A_far|+|M_far| <= 2e` and
   `|A|+|M|+|A_far| <= s+2e`.
3. `research/criticality.md`: edge-minimal spanning reduction preserves
   order and independence number and yields alpha-criticality. A critical
   edge witness maximizing overlap with a fixed maximum set has an exact
   Hall-tight-set restriction. A genuine minimum-order counterexample also
   retains its derived independent-set neighborhood expansion. Do not
   simultaneously assume edge-maximal C4 saturation and edge-minimal
   alpha-criticality.
4. `research/frozen-critical.md`: a nonempty-edge alpha-critical C4-free
   graph has no frozen maximum independent set of size at most four. This
   has two independent hand reviews. The unrestricted no-frozen question
   remains unresolved here, and would not itself give the required power
   estimate. The note records exact bounded examples and the limitations
   of uniform and selective subdivision constructions.

The last exact-two run checked 172,510 graphs and 564,940 maximum independent
sets. This includes exhaustive labeled C4-free graphs through seven vertices,
400 specified-seed samples on larger orders, and 73 targeted completions.
Only the first range is exhaustive over all graphs. Finite absence of a
counterexample to the stronger arbitrary-support guess is not a proof.

## The actual missing mathematics

The fixed positive exponent still needs a general structural estimate.
Supports entirely in zero-private roots and mixed supports with at least
three roots are uncontrolled by the new private-optimality balances.
The all-positive-support bound `s+2e` for arbitrary support size also remains
unproved; only its exact-two version has been established by hand.

Two useful next directions are to formalize the exact swap/budget interface
and to research the zero-private case with the actual minimal-counterexample
expansion retained. Any new mathematical assertion needs an independent
proof review and a counterexample search appropriate to its hypotheses.
These are research directions, not asserted reductions that solve the root.

Avoid recorded dead ends: bounded local exchanges are automatically blocked
below the sharp `r^2` anchor threshold; uniform-support bounds optimize only
to logarithmic savings when r grows; unique maximum sets need not have
independence at least half the order; edge-critical odd cycles have only two
positive private roots; two-anchor matchings and special polarity families
do not provide the universal theorem. Read the saved original brief and all
research notes before repeating a construction.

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
