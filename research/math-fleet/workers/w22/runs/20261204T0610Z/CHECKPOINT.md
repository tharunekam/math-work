# w22 research checkpoint

## Actual outcomes

The run established and kernel-checked one support implication, `W22Bridge.log_bound_of_discrete`. It did not establish a new catalog solution, full child disproof, original Erdős conjecture, or cash-prize result. No new upstream submission was made.

Two earlier fleet packets were found already integrated into canonical upstream main: `mo-264127.R1.H1` and `oeis-a276825.R1.H1`. Their exact accepted packet bytes match canonical commit `8126da9271f0e6aa5089621a7f04cd63d39fe755`. These are historical completion reconciliations, with original authorship preserved. The full evidence is in `audit/landed-proof-reconciliation.json`.

## Verified support implication

The final source is `erdos32-log-bound-h2/LogBridge.pinned.lean`. It converts the exact discrete Erdős 32 logarithmic-bound hypothesis into the pinned Formal Conjectures real-logarithmic statement. The same set A is retained. Prime coverage becomes an eventual statement, while the counting bound follows from `Real.natLog_le_logb N 2` with real constant C / log 2. The lemma proves an implication and supplies no independent witness for its premise.

- Lean: 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Final source SHA256: `81ea0e8ad5e931bd877a192f0b3595b7e0f29d99ebea0d094c575dfa5d69418f`.
- Remote and compiled Git blob: `f05ece323ee715cca1ad902e02f46492c144aacb`.
- Compiler exit: 0; no warnings; empty stderr.
- Reported axioms: `propext`, `Classical.choice`, `Quot.sound` only.
- Independent final-source review: `erdos32-log-bound-h2/REVIEW-pinned-bridge.json`.
- Full command and stdout: `erdos32-log-bound-h2/LogBridge.pinned.receipt.json`.

Compilation used the pinned FC checkout with `lake env lean` on the exact source. No checker, allowed axiom list, or enablement marker was changed.

## Target dispositions

| Exact target | Disposition |
|---|---|
| `Erdos32.erdos_32.variants.log_bound.R1.H2` | INELIGIBLE. Exact desk returned 404 `not_found_or_solved`; canonical lint rejects step disproofs. The full child theorem was not integrated or verified. |
| `Andrica.andrica_conjecture.R1.H2` | Not claimed as a proof task. The exact interval assertion is a full half of Oppermann's conjecture; no complete strategy was established. Desk lease released successfully. |
| `mo-337847` | Excluded because PRs #179435 and #179272 contain the exact proof file. Desk lease released successfully. |
| `Erdos657.erdos_657.variants.higher_dim.R1.H2` | Not claimed as a proof task. The statement retains a substantial subcubic geometric incidence obligation; no complete strategy established. Desk lease released successfully. |
| `Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H2` | Excluded: pending API revealed PR #183895 and actual changed-file API confirmed the exact path. No lease or claim was made. |
| `Constant14.c14_ge_4` | Excluded: the exact live brief explicitly says ALREADY SOLVED and credits the earlier contributor. No lease or claim was made. |

## Selection evidence and ownership

The audit files preserve bounded candidate searches, exact prior filings, live status checks, and source fingerprints. None of these searches proves that all other open targets are impossible. Canonical proof-file absence alone does not establish eligibility. GitHub search and the pending API each missed some filings, so both must be followed by exact changed-path checks.

The old central registry still labels the two historical packets accepted based on fork-era tracking, while the newer operations registry records submitted. The unmodified operations planner returns `legacy_accepted` for those records. The run preserved new canonical integration evidence on w22 without bypassing the planner or overwriting another worker's state.

The attempted earlier cleanup registry update was not acquired: readback found no task owned by this run. All site leases created during selection were released successfully. No new proof is READY_FOR_PUBLISH. Active work owned by other workers was left untouched.

## Durable milestones

- `fb100c00607e978a14baaa94f70643a00c6077ed`: checked standalone log bridge and ineligibility evidence.
- `9035011410dbfde1ee8a42dff5e0759c9ba5a6e3`: exact-byte reconciliation of two earlier landed proofs.
- `a58912264598ceb13fa7b67e61ada26c8a3f6f00`: clean pinned FC implication, full receipt, allowed axiom audit, and independent review.

## Continuation requirements

Refresh upstream main, all relevant fleet claims, fork branches, open and recently merged PRs, and live status before selecting a new exact target. Preserve filing priority and all active ownership. Acquire and confirm the exact desk eligibility and worker claim before proof work. The stopped child disproof must not be submitted through the disabled step-disproof route. A new support lemma or a reduction alone does not solve its parent.

## Bounded final cash-family screen

The final independent slice examined 92 canonical prerequisite files and 196 child declarations across 11 cash-problem families. It found 62 canonical proofs, 17 additional pending-cache collisions, 7 additional exact open-PR collisions, and 110 remaining children for which no complete positive strategy was established. Residual children were left unclaimed; they are not certified unclaimed or impossible. See `audit/positive-cash-screen.json`.

## Run status

CHECKPOINTED_NO_ACTIVE_CLAIM. No site lease or central task is held by this run. No unattended proof-solving process or indefinite background loop is running. A future execution must resume from the committed evidence and refresh live state.
