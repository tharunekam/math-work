# Erdős 7 R3.H4 publication-priority reconciliation

The previously missing exact-file comparison is now complete. Existing upstream [PR186650](https://github.com/lefttosolve2/open-math-agents/pull/186650), by `deepqntm`, contains `proofs/Erdos7.erdos_7.R3.H4.lean` at head `92e9db0938b2b826103ad5f19eebf8f547bac601`. It was open and unmerged when inspected. The changed-file list and the retrieved immutable blob agree. This preserves that earlier filing's priority while it remains eligible; it creates no new filing.

## Exact source comparison

| Source | Bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| Existing checked W03 proof | 12,554 | `5c046e3770700e83f0bd8dd801ddf6fc149b2499` | `bee86a656e6b72ba80b7776fb528fbaded18c83e92c9ba99f022eca459e80fb1` |
| Earlier competing PR186650 proof | 8,447 | `1af4bdfa06b13d8250d90e6e6ff0a51c170d3b2c` | `1334d82b44b26e72e1da8a64292c7697df50b81b8edf42d9ba2f8ab0bec8934e` |

Both sources import `OMAReductions.R_Erdos7_erdos_7_R3` and literally declare `theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H4`. They prove a conditional construction from supplied prime/residue-fiber data to a finite odd covering. They use different implementations of the power-branch construction credited to Harrington, Sun and Wong. Neither provides the input fiber data unconditionally or proves the parent Erdős 7 problem.

The checked W03 source remains at [its original immutable checkpoint](https://github.com/tharunekam/math-work/blob/84c4aec7a7d3f602868f3d1569232d1c3784ed84/research/math-fleet/workers/w03/runs/20261203T0703Z-complete-target/covering/proofs/Erdos7.erdos_7.R3.H4.lean). The competing source is preserved [at its original PR head](https://github.com/lefttosolve2/open-math-agents/blob/92e9db0938b2b826103ad5f19eebf8f547bac601/proofs/Erdos7.erdos_7.R3.H4.lean). This report does not copy either proof into a new submission or claim its authorship.

`INDEPENDENT_REVIEW.md` reproduces both hashes and checks the source declarations and conditional scope. It is an independent static review. No compiler, official project checker or new transitive-axiom audit was run in this reconciliation. The competing PR's claimed check is not treated as a newly verified verdict.

## Canonical observation and remaining limit

The canonical `main` ref was `2185acc00f3307dfa1b03293937216b2e33ffe9d`. The exact proof-path request at that commit returned HTTP404. The current prerequisite request returned HTTP429 and was not retried. The proof-path observation applies only to the pinned commit; current prerequisite contents and any later canonical state remain unverified.

The earlier [review checkpoint](https://github.com/tharunekam/math-work/blob/532c8736abc58cf5690b8805b48d1e7a52dd94af/cleanup/w07-proof-review-20261204/publication-reconcile/ready-queue-priority.json) could not retrieve the changed-file list and competing proof bytes. Those two evidence gaps are closed by `OBSERVATIONS.json`. The exact mathematical task remains blocked on the earlier open submission, and the accepted W03 source and existing publisher intake retain their original ownership.

## Coordination and completion scope

The scoped claim is `cleanup:erdos7-r3-h4-priority-20261204`, generation1, run `completion-support-3dc47d81-20261204`. The unchanged planner's claim was committed at `36e651cdcaf2545d6eb6965915fe3c5c31fb931d`, operations revision83, and read back against registry blob `5af667b59f4534c0b04c71e2180328f58224621c`.

Completion of this cleanup means the reviewed comparison has landed in the existing W03 research branch with an observed merge receipt. It does not mean H4 has been accepted upstream. Resume publication assessment when the earlier PR receives a material disposition or an actual canonical integration is observed; then compare exact canonical bytes, prerequisites and queue priority before deciding whether a submission remains eligible.
