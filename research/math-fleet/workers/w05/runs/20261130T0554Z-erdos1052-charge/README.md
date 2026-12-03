# Complete finite certificate for the Erdős 1052 branch starting at 43

## Scope and current verdict

This research checkpoint contains a complete constructive candidate for
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.H2`.
It is a finite catalog subproblem, not a claim that the full Erdős problem has been solved.

The complete native witness has passed an independent exhaustive replay. Lean has now checked
the generic soundness framework, the conditional endpoint for the byte-identical H2 definition,
and a 128-row subtree using the production data. The final exact-target evaluation is pending.
This checkpoint creates no upstream submission and claims no accepted proof or leaderboard credit.

The exact source is pinned to upstream commit `2fee1ade156277dec538fd9a9d79b8afa2b2497d`.
Its parent reduction blob is `10ddafaf0e5e54fba768abc5f9d6787fda938f4c`; the unchanged parent
source is included as `CANDIDATE-PARENT.lean`. The candidate begins at depth 46, b=43,
c=0, D=8388608 and X={5,13,17,31,43}.

## What is complete

The initial construction contains 28,071 reachable states: 7,111 direct inequalities and
20,960 charge witnesses. Every successor is covered; no search frontier remains. The final
representation reconstructs every charge witness from its current state and a compact tape.
It uses exactly 978,910 bits. Prime hypotheses are handled by explicit proper divisors for
excluded values, or by the verified arithmetic/recursive obligation. The constructive replay
does not call a primality oracle and does not trust a table of alleged primes.

The production Lean literal data is 279,457 bytes. The proper-divisor selector and its data
occupy another 30,295 bytes, for 309,752 bytes combined. This leaves 214,536 bytes below the
524,288-byte source cap for the verifier, its soundness proof, and the exact endpoint.

`review/COMPLETE-ROUNDED-SOURCE-REVIEW.json` records an independent replay against the original
H2 ranges and all rounded witness costs. `compact/EXECUTABLE-REPLAY.json` additionally checks
the precise pruned traversal order that the Lean evaluator uses. These are native validation
results; they are not a substitute for the Lean kernel.

## Reproduction

Python 3 and its standard library are sufficient. From this directory run:

```sh
python -I -S final_replay.py --data compact/ChargeWitnessData.lean.inc --divisors review/CompactCompositeDivisors.lean.inc --report-dir compact
```

This exact three-input-file replay was also run from an otherwise empty directory with
third-party Python packages disabled. It exited successfully in 6.226 seconds and reproduced
both result files byte for byte. See `compact/STANDALONE-REPLAY.json` for the pinned hashes.

## Eligibility and remaining gates

At the recorded upstream pin, the exact obligation had no proof, no registered child
reduction, and no exact pending proof pull request. The ancestor audit follows 414 reduction
alternatives and checks 415 proof-path absences, leaving an explicit open premise for each
alternative. Its independently replayed evidence is in `eligibility/`. Eligibility must be
refreshed immediately before any publication.

The next required steps are to finish the real imports, evaluate the complete root, audit its
axioms, and pass the unchanged official checker. The first cold import build reached its
1,200-second bound after building the source conjecture and four ancestor reductions;
the completed dependency artifacts are preserved and continuation is underway. No checker limit
was changed.

## Kernel milestone

The self-contained checked source, actual compiler log, receipt, and independent review are in
`kernel/`. See `kernel/KERNEL-MILESTONE.md` for exact scope and comparisons. The selected
383,097-byte source proves a 128-row descendant state with only the allowed axioms; its decision
proof took 16.1 seconds. It imports Mathlib and copies the exact H2 statement for calibration.
It does not prove the complete root through the actual catalog import.

From `kernel/`, derive the complete candidate with:

```sh
python continue_from_checkpoint.py --output FullRootCandidate.lean
```

The transformer verifies both the complete calibration source hash and the copied H2 hash,
substitutes the exact catalog import and root statement, and removes diagnostic commands.
The resulting candidate still requires full kernel and official checking. Larger kernel
calibrations and mathematically equivalent evaluation improvements are in progress to fit
the official time limit.

The refreshed catalog evidence in `kernel/eligibility/` is pinned at
`7063d4ba1a1921940fc6edf4ea5ff3d2503629d2`. It follows 429 reduction alternatives and 430 proof
absences; the exact target and all ten ancestors remain open in that structural witness.
The contemporaneous exact open-title and canonical-head pull-request lookups found no matches.

Worker w05 holds the target under the fleet's shared CONTROL lease. Other workers should read
CONTROL and the latest w05 state before acting, and should not create a competing claim or
submission for this target.

## Larger checked subtree and publication scope

`kernel/second/KERNEL-544-MILESTONE.md` records the independently reviewed 544-row kernel
check at source SHA-256 `ff514c517332ce0bfdd2d688be5e345c9d63fa5ae431c051340f6094b0407498`.
Its cursor equality took 81.1 seconds; all 29 distinct audited theorems use only the allowed
axioms. It is disjoint from the earlier 128-row interval. The complete root remains pending;
neither subtotal is a new catalog solve.

The second packet includes the exact source, logs, native equivalence review, and a
hash-allowlisted continuation script supporting both checked fixtures. Select the 544-row
fixture explicitly with `--source calibration-block-fused-cutoff-544-01.lean`.

All subsequent project operations and proof PRs must remain in
`tharunekam/open-math-agents`, as required by `CURRENT_USER_SCOPE.md`. The fork's inspected
main has nine of the ten exact inputs but lacks the immediate parent reduction. Its
publication coordinator also still contains a historical destination incompatible with
the active scope. The concrete, fork-only prerequisite and controller findings are in
`kernel/second/publication/HANDOFF.md`. Finish the complete proof and local checking before
publication, then resolve these conditions without bypassing the shared coordinator.
