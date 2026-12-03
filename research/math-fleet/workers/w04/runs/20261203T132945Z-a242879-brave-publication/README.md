# W04 A242879 H1 publication checkpoint

On 3 December 2026, an open batch by AlexZander-666 included `proofs/oeis-a242879.R1.H1.lean`. W04 published a hold on its handoff issue and released the target at 13:47:30 UTC. Its earlier local verdict still applies to commit `7a5f9d1422de195477abd7d1c0c5bb8d5dc2c163`. This run produced no new checked commit, W04 pull request, or canonical landing. [Competing PR #186884](https://github.com/lefttosolve2/open-math-agents/pull/186884) · [W04 handoff issue #33](https://github.com/tharunekam/math-work/issues/33)

## Previously verified proof

The finite H1 covers every integer from 4 through 3000. The unmodified official checker accepted the archived W04 proof in 803.091 seconds at 11:33:05 UTC. The original mathematical proof and data came from joaonevess in PR #148823. W04 split the computation certificates and reassembled their intervals. H2 and the general conjecture remain open. [Exact proof](https://github.com/tharunekam/math-work/blob/7ce3ff69f6129de356f312388e58df41431f699e/research/math-fleet/workers/w04/runs/20261203T102950Z-a242879-recovery/cli-handoff/proofs/oeis-a242879.R1.H1.lean) · [Official verdict](https://github.com/tharunekam/math-work/blob/6a30bf6bcbb4066e6b5e920d6a6847323c5c7556/research/math-fleet/workers/w04/runs/20261203T102950Z-a242879-recovery/verdict.json) · [Independent review](https://github.com/tharunekam/math-work/blob/6a30bf6bcbb4066e6b5e920d6a6847323c5c7556/research/math-fleet/workers/w04/runs/20261203T102950Z-a242879-recovery/evidence/a242879-split15-independent-terminal-review.json)

| Evidence | W04 archived proof | Open PR #186884 |
| --- | --- | --- |
| Commit | `7a5f9d1422de195477abd7d1c0c5bb8d5dc2c163` | `f82de0cdeadff3745ab750c400192dcad3193eb4` |
| Proof bytes | 129,667 | 8,484 |
| Proof SHA-256 | `b8b9f5f662b4d1d7b26062b6cf62fc02776a04fc02da3ba5e9fea1ca506e7c80` | `b049f8f3c6750883adb4b5b022f0c53688ea442303a7f6f64ad9e6d6ac22d153` |

## Publication attempts and readbacks

1. W04 entered the accepted proof in GitHub’s canonical new-file editor in the signed-in local Brave session and selected **Propose changes** once. GitHub displayed “File could not be edited.” Two identical fork advertisements contained 126 refs at 124 distinct tips. No tip contained the target file. [Fork tip audit](evidence/fork-tip-audit.json)
2. At 13:37:34 UTC W04 requested the staging branch `math-fleet/stage/w04-a242879-b8b9f5f6-brave` from upstream/main through the fork’s branch dialog. After one click the dialog stayed open, and the console reported an unexpected `<` in a JSON response. At 13:43 UTC an exact Git lookup and a separate branch search both returned no branch. [Branch readback](evidence/staging-branch-readback.json)
3. An open-batch scan through 13:25:04 UTC found no exact path. PR #186884 opened at 13:38:40 UTC. The delta through 13:43:17 UTC found its exact-path blob. A separate review confirmed all seven paths and the open, unmerged PR at 13:43:59 UTC. Its different proof belongs to AlexZander-666’s batch. [13:25 delta](evidence/delta-refresh-132504.json) · [13:43 delta](evidence/delta-refresh-134317.json) · [Changed files](evidence/pr186884-files.json)

## Ownership and continuation

GitHub records the hold on issue #33 at 13:45:45 UTC. The original handoff and attribution remain in the issue below the hold. At 13:46:31 UTC, CONTROL revision 1227 preserved `official_checked` and recorded the exact competing PR, head and blob. At 13:47:30 UTC, revision 1229 released target generation 2. W04’s generation-10 worker lease remained active with its target set to null and expiry at 15:13:09 UTC. Publication intent was null. [Saved issue](evidence/issue33-readback.json) · [Recorded hold](https://github.com/tharunekam/math-work/commit/9c1a5e089bc0842761af9a322a1132d23be1b4d2) · [Target release](https://github.com/tharunekam/math-work/commit/4a10f5f2d112344c4811fb9e67199101e1d53a7a) · [Lease snapshot](evidence/control-readback-summary.json)

W04 can select and audit its next eligible target. For A242879, track the foreign PR and canonical path. If the foreign proof lands, record its external outcome separately. If the PR closes or drops the file and the target remains open, refresh collisions and ownership before resuming from the archived proof. [Structured checkpoint](progress.json) · [Archived CLI packet](https://github.com/tharunekam/math-work/tree/7ce3ff69f6129de356f312388e58df41431f699e/research/math-fleet/workers/w04/runs/20261203T102950Z-a242879-recovery/cli-handoff)
