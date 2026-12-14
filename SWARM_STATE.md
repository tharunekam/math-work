# Eight planar sites have two rare distances

Problem ID: `erdos-132.R1.H1.R2.H3.R1.H2.R1.H1`  
Problem URL: https://lefttosolve.com/p/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1  
Status: **SUBMITTED — signed receipt 85122; last observed queued, canonical merge pending**  
Session: `sess-20261211-2244-a0bd`  
Claimed at: 2026-12-12T01:16:00Z

## Exact scope and ownership

| Work item | Status | Owned paths or integration point |
| --- | --- | --- |
| Restore the four intended real inequalities in the existing eight-site source | PROVED(sess-20261211-2244-a0bd) | `lemmas/erdos132-session-a0bd/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.lean` |
| Authenticate the original rejection and run the current unchanged stock checker | PROVED(sess-20261211-2244-a0bd) | `verification/erdos132/session-a0bd/`, `.github/workflows/erdos132-eight-a0bd.yml` |
| Publish the exact verified registered H1, if still eligible | SUBMITTED — official signed receipt 85122 (queued) | Follow https://lefttosolve.com/r/85122; do not duplicate the existing filing |

This continues the stale eight-site support task `cleanup:support-b51e2cd40fd129c6f1606018f86a2363d4efb2e0f030789ef6ed0d4bf3941ca6`, generation 2, atomically claimed and read back on `agent-operations` at `72cf9174738c2c69875f83767a75e901824fcd26`. The original worker `w9061638` branch remains `a374d65650045828021e392380e019c2d942049c`, last updated 2026-12-09T14:05:41Z, with its previous lease expired at 2026-12-09T15:55:56Z. Preserve W50 and w9061638 authorship, source history and all independently owned work.

The seven-site proof, its existing signed receipt 81128, nine-or-more-site H2, and unrestricted Erdős 132 root are outside this claim. No source or record belonging to those scopes is changed.

## Exact registered statement

Target file: `proofs/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.lean`.

```lean
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro A hcard _ _
  exact Erdos132.DiameterSeparation.two_rare_of_card_eight A hcard
```

The canonical H1 is exactly: every finite planar set of eight points having between three and four distinct distances has at least two rare distances. Its parent reduction is `reductions/erdos-132.R1.H1.R2.H3.R1.H2.R1.lean`, historical blob `3ff84e9a77879fa732bfddf3bf86957cd0c22929`. The final registered type guard is retained without alteration.

## Original source and actual failed receipt

Original source commit: `0027ef131f92159da621665ce71fe6901e9f1391`. Path: `research/math-fleet/workers/w9061638/submission/proofs/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.lean`. It is 440,653 bytes, Git blob `078c9bf9a070071e168b93f8f15540ca5f5ba15c`, SHA256 `2aeaf8b3d707b37d3cd68b1b1c5ca243be96fb317eac007aed4caf021f041478`.

Original run [48312077606](https://github.com/tharunekam/math-work/actions/runs/48312077606), job 148331600475, completed with a green workflow. Its actual stock proof verdict is **rejected**, reason **does not compile**, process exit 1. Artifact 16334020916, `w50-kite-eight-official-48312077606`, is 135,141 bytes and independently hashes to `08f1743efb167277e4d5c35c8c16c8262de3240aea106e868bc9cedc0037b2f8`. A green wrapper is not an accepted proof.

At source lines 7017–7018, each of four intended comparisons spells `≤sqDist` without whitespace. Lean reads the token `≤s` as `Graph.IsSpanningSubgraph`, leaving the unknown identifier `qDist`. The resulting failure to elaborate `opposite_sides` causes the later errors at 7085–7086. The proposed change only inserts spaces around these four inequality symbols. Preserve the rejected bytes and prove the exact reverse edit recovers them. Current compilation remains mandatory.

Remaining literal proof placeholders: **0** in the original source. This is not a compilation or axiom-acceptance claim; the rejected run reports `sorryAx` after elaboration failure.

## Priority observations before this claim

At 2026-12-12T01:13:10Z, the exact all-author signed queue returned an empty earliest map. The proof path returned HTTP 404 at canonical `aed6d05bc9a371117f7e354194ef9cb0a144dc64`. All nine open upstream PRs returned by the exact-target search were inspected by their complete file inventories; none changes the exact target proof. The fork open-PR search returned zero matches. The current publisher intake has no exact target entry. A fresh canonical parent-source fetch was rate limited and is not treated as a verified byte comparison.

Recheck all exact paths and current ownership before filing. Do not duplicate a newly observed receipt or competing submission. The current receipt must bind the unchanged upstream checker, full ancestry, Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and the repaired exact source. No acceptance or root solution is claimed at initialization.


## Source repair prepared — sess-20261211-2244-a0bd

Checkpoint 2026-12-12T01:49:00Z. The interruption of this session delayed runner preparation; the existing narrow operations lease remains owned by this session. The exact four-space repair is complete and independently approved by the root reviewer. Source SHA256 is `8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4`, Git blob `249a58f695b9c69d6eed1fd3586c9039530340c5`, 440,657 bytes. The reverse edit recovers every original byte; the final exact `OMA.solution` adapter and all original attribution are unchanged. This is a source-repair checkpoint, not a Lean acceptance.

The complete original rejected receipt and source are archived under `verification/erdos132/session-a0bd/original/`, with the authenticated ZIP, actual exit 1 and actual rejected verdict retained. The current canonical parent blob is now independently confirmed by native Git tree inspection at `aed6d05bc9a371117f7e354194ef9cb0a144dc64`; the exact target proof remains absent there. All five canonical ancestor blobs, the complete tools tree, and the catalog are pinned in the new driver.

`verification/erdos132/session-a0bd/check.py` adapts the original W9061638 checker driver to this single source. It creates a clean one-file local candidate directly on the immutable canonical base, retains the unchanged stock 1200/1800-second limits, permits only the original narrowly diagnosed import-build warmup, and requires a real accepted stock verdict/exit 0, guard confirmation, audit nonce and allowed axiom report, then a separate zero-warning standalone compile. A rejected verdict makes the new workflow fail. The prepared workflow remains inert until independent runner review; no new Lean outcome or publication is claimed.

The source-repair and stock-replay claims remain CLAIMED(sess-20261211-2244-a0bd, 2026-12-12T01:49:00Z). Publishing remains OPEN pending genuine acceptance and a renewed exact-path priority check.


## Exact current-stock replay activated — sess-20261211-2244-a0bd

2026-12-12T01:53:00Z. The root reviewer independently read and approved the complete driver/workflow, and both root and audit_index approved the exact four-space source. The durable preparation packet is `14cf12ae72040811b1a7a443c0ca10a8ec5ae582`. The reviewed driver SHA256 is `4718cf4bd0e7570ebdb92967d9fc28c7abffe940b7449c8508d4ce302cbcc09a`; the activated workflow bytes exactly match prepared SHA256 `c27b4b8ceb3ea78c2d4ef012b7d97a3c80344f40b4365e25bf4fa3f1e0cdea67`. This activates one bounded stock run against the immutable checked canonical base. Run ID and actual outcome will be recorded after GitHub readback. The compiler gate remains pending; publishing stays OPEN.


## Actual launch and independent gate review — sess-20261211-2244-a0bd

Observed 2026-12-12T01:56:46.252615+00:00. The activation commit is `bb8f7e83983535f58dc85751186a24a5347534ff`; actual [run 48915539417](https://github.com/tharunekam/math-work/actions/runs/48915539417), job `150441461950`, was created at 2026-12-12T01:51:43Z. The earlier activation-note clock was a preparation estimate; this API timestamp is the actual launch time. Exact source authentication, canonical tools/ancestry, one-file candidate creation, compiler installation and Mathlib authentication all passed. The actual stock/standalone step is in progress. No repaired-proof acceptance or publication is claimed.

Both root and audit_index approved the complete frozen driver/workflow. The audited scope is the official exact registered H1 signature guard plus standalone compile; no separate expanded-type audit or auxiliary request file is claimed. `launch.json` and `independent-review.json` preserve the actual bindings and review limits. Operations generation 2 was renewed at `6dd0807d396bb9f970aee60a08ee7ec03280de99`, checkpointing the actual launch head and expiring 2026-12-12T03:21:49.846646Z. All narrow source/replay claims remain held by this session; publishing remains OPEN.


## Exact repaired H1 genuinely accepted — sess-20261211-2244-a0bd

2026-12-12T02:02:36Z. [Run 48915539417](https://github.com/tharunekam/math-work/actions/runs/48915539417), job `150441461950`, finished successfully. Artifact `16591126553` is 83,723 bytes; its GitHub digest and independently downloaded ZIP both equal SHA256 `e71955b7f613953e5ae8429b259bbb22276085db4d2cd98da3fbcf0877f60ad9`. The complete raw receipt, source, metadata and recomputed authentication are archived in `verification/erdos132/session-a0bd/initial-run-48915539417/`.

The actual unchanged stock checker returned **exit 0 / accepted** for the exact registered H1. It checked the 440,657-byte source SHA256 `8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4`, local one-file candidate `51aea4fa3fdd03c60e101b68cce9a13585bc65ac` directly on immutable canonical `aed6d05bc9a371117f7e354194ef9cb0a144dc64`. Its genuine log contains the exact signature guard and `OMA_AUDIT_7c8ef9432ca1070ccb1f0ae85711b343`; the complete axiom set is only `propext`, `Classical.choice`, `Quot.sound`. The separate identical-source standalone compile also returned exit 0, with zero warning/error messages, zero non-JSON output and empty stderr. All five canonical ancestors, the full tools tree, FC, every package revision and Lean compiler were authenticated by the frozen run.

Source repair and initial verification are now PROVED(sess-20261211-2244-a0bd), with **0 sorry / 0 admit / no custom axioms**. Original W50 mathematics and w9061638 assembly remain credited. This is acceptance of the exact registered eight-site H1, not an unrestricted Erdős 132 solution. The source was only changed by the four documented token-separation spaces.

Publishing remains OPEN while this session refreshes canonical absence and all-author filing order. A second frozen gate will check the actual source-only submission-fork commit unchanged before any upstream PR. The prepared `check-fork.py` and `prepared-fork-workflow.yml` are inert; no fork commit or publication is claimed by this milestone.


## Atomic publishing claim — sess-20261211-2244-a0bd

2026-12-12T02:07:00Z. **PUBLISHING(sess-20261211-2244-a0bd, 2026-12-12T02:07:00Z)** for this exact H1 only. All-author signed-queue lookup at02:04:29Z is empty; the separate same-account pending lookup is empty with its explicit asOf01:49:10Z. All nine current matching open upstream PRs were re-read through their complete changed-file inventories: none contains this exact proof. No fork PR or publisher-intake entry matches it. The exact proof remains absent from freshly fetched canonical `294197a77e1bd430e6339830195952a35973009b`. Full primary snapshots are in `fresh-priority-before-fork.json`, `fresh-canonical-before-fork.json`, and `fresh-ownership-before-fork.json`.

The five canonical ancestors, official `check.sh`, lint, proof checkout, large-proof rules, and catalog are byte-identical to the accepted initial gate. The full tools tree changed only in `tools/merger_takeover`, so the clean-fork wrapper explicitly pins the new full tree `a5c506804bdf1b324f0661b44ec58f93eab1952b`; the original reviewed checker driver is unchanged. The current operations generation2 lease was renewed/read back at `364244538a0548ea9ef1780d19fc4c62161dcf6f`, expiry03:34:59Z. No competing owner of this narrow scope was observed; unrelated owners and original W50/w9061638 credit remain intact.

Next: create the exact source-only fork commit directly on this refreshed canonical base, run the unchanged stock and standalone gates against that actual pushed HEAD, then open the authorized upstream batch PR after final receipt/priority review. No upstream submission has yet been made.


## Actual one-file fork candidate and clean-fork gate — sess-20261211-2244-a0bd

The publishing claim `4fab30ab0dbdf0c5a761e6d4bce18a5d78f579de` was pushed, immediately read back, and fetched before creating the submission branch. The exact new fork branch is `tharunekam/open-math-agents:submission/erdos132-eight-sess-20261211-2244-a0bd`, commit `27cfc8fdd6871a9254aa6672cfe2c5950def2aa1`. Its sole parent is canonical `294197a77e1bd430e6339830195952a35973009b`; both connector readback and native Git confirm its only diff is addition of the exact registered proof. The source SHA256 remains `8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4`. No notes, ledger, workflows, or artifacts entered the fork.

The independent audit_swarm reviewer rehashed all23 initial artifact members, matched the actual source, checked the exact guard/nonce/axioms and all five command exits, and independently read successful run/job metadata. The actual-fork wrapper SHA256 `84fe4692a8ed81a07a804d2f0523e2bb427a2582852fd6737a4ce43e60ad1077` and workflow `579235aefec45d5306c1d29534a50afde589ef22c37071b773796696f75dbcf5` were approved by reviewer and root. They authenticate the already-pushed commit and never manufacture or replace the candidate. The underlying approved stock driver remains byte-identical.

`fork-request.json` freezes the exact fork commit, parent, source and initial accepted receipt. The new dedicated math-work workflow is activated by this checkpoint; its actual run and outcome must be recorded after API readback. Fork Actions remain untouched. Publishing remains held by this session pending that gate and final filing reconciliation.


## Actual clean-fork run in progress — sess-20261211-2244-a0bd

The frozen activation head is `79c0ef253480d37a8ec617fa598899f887dc85ca`. Actual [run 48917469801](https://github.com/tharunekam/math-work/actions/runs/48917469801), job `150447973988`, was created2026-12-12T02:10:01Z and has passed the unchanged fork source/canonical parent/sole-file diff gate, compiler install and package authentication. The actual stock plus standalone check is still running. `fork-launch.json` records these bindings; `authenticate-fork.py` will independently verify the downloaded artifact.

This session's root tested the explicitly authorized upstream PR action for another exact verified H3 and received HTTP403 “Resource not accessible by integration”; the previously available Brave connection also fails before page access with “Browser access requires the originating browser context.” These are observed session capability limits, not an E132 PR outcome. This E132 agent will not repeat the same denied permission probe. After actual-fork acceptance and final duplicate checks, use the documented `math-work:main` publisher intake with exact source/accepted raw verdict/immutable fork/body. An intake entry is READY_FOR_PUBLISH, never proof of a PR or signed filing.


## Actual pushed-fork proof accepted and independently authenticated — sess-20261211-2244-a0bd

2026-12-12T02:16:44Z. [Actual fork run 48917469801](https://github.com/tharunekam/math-work/actions/runs/48917469801), job `150447973988`, completed with **real stock exit0 / accepted** and a separate wholly quiet standalone exit0. It checked the exact already-pushed fork commit `27cfc8fdd6871a9254aa6672cfe2c5950def2aa1` unchanged, with sole canonical parent `294197a77e1bd430e6339830195952a35973009b`, one added proof, and the same source SHA256 `8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4`. Artifact16591726753 is83,950 bytes and independently hashes to `7fbf1c336f541efb3d0262d024afc40597e19e94e10d8d5767643fbbbc07f407`.

The raw official log contains the exact H1 guard, nonce `OMA_AUDIT_6d56d289bd38954799cdbe4959711dc3` and only `propext`, `Classical.choice`, `Quot.sound`. Complete commands, source, streams and raw verdicts are preserved in `fork-run-48917469801/`; `clean-fork-receipt.json` summarizes the actual bindings. audit_swarm independently checked the fresh fork Git object and one-file parent diff, fresh GitHub job metadata, all23 ZIP members and raw hashes, all five command exits, exact guard/axioms and complete silence of the standalone compile. Its approved review is `independent-fork-acceptance-review.json`.

Final all-author queue at02:17:33Z remains empty. The explicit same-account pending index is empty with asOf02:04:36Z. The actual fork has no upstream PR; all nine searched open PR inventories again exclude the exact target. Newly observed canonical `1a0ebcc234cfc5dde9f213234c5cf67df37833e8` still lacks the target; its complete tools tree, catalog and all five ancestors exactly match the clean-fork checked base. The accepted fork remains immutable; no unchecked rebase was made. Full final observations are archived in `final-priority-before-intake.json` and `final-current-upstream-review.json`.

Both proof gates are PROVED(sess-20261211-2244-a0bd), with zero placeholders and no custom axioms. Publishing ownership remains temporarily held solely to finish the authorized main intake fallback. The preserved n2xr H3 row was restored independently by root at main `d3e266f4f2d13d26f71ccd8498bcfe48153da06f`; the E132 intake must append only its own row and preserve all158 existing entries and groups. No E132 upstream PR, signed receipt or merge is claimed.


## Durable publisher handoff and clean ownership release — sess-20261211-2244-a0bd

The authorized fallback is now concrete on `math-work:main` at `4d7c488ad8ecf2ab0189adafe4199a3ab3253c68`, sole parent `d3e266f4f2d13d26f71ccd8498bcfe48153da06f`. Connector CAS and immediate API/native readback verified the159-entry manifest, blob `73ad0d2847858f3c640ee4d8c801347e16db3efb`. Exactly one E132 row was appended; all158 prior entries, paired submissions and groups remain unchanged, including exactly one restored n2xr H3 row. Six new owned archive files provide the unchanged proof, exact raw accepted final verdict, independent review, full clean-fork summary, immutable fork/base/hashes and ready-to-post `[batch]` PR body.

The main packet is `verification/oma-publication/erdos132-session-a0bd/HANDOFF.json`; the source and raw verdict hashes are `8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4` and `a80969b3b3e784afdd0561535eb29d1097c74084e4fb7ce76396de449bf3ecf6`. The complete accepted evidence remains immutable at `d441ab1f7425c8d0cc0d5779eaa0decf266cc72b` on this problem branch. Local branch packet `READY_FOR_PUBLISH.json`, `PR_BODY.md`, `intake-prepared-review.json` and `intake-readback.json` bind the same result.

**Publishing ownership is released back to OPEN / READY_FOR_PUBLISH.** Both proof/verification work items remain PROVED(sess-20261211-2244-a0bd); there are no unfinished lemma claims and no proof goals to hand off. The operations generation2 task is immediately transitioning to ready with this immutable checkpoint, which clears its lease. A final readback will record that operations commit. Preserve W50/w9061638 authorship and the accepted source exactly.

No upstream PR, signed receipt, merger run or canonical landing is claimed. The observed session integration403 and unavailable Brave context require the user-authorized automatic-publisher fallback. A successor must first read the current canonical exact path, pending PR and signed receipt views, then follow the existing intake/filing rather than duplicating it. The only remaining work is publication and its actual official disposition.


## Operations lease released and handoff closed — sess-20261211-2244-a0bd

The original fleet planner's `ready` transition was committed on `agent-operations` at `0c9a5534236afe21d0ac48bacb7cf16e9d60cfff`, parent `77094a8c771bc16d1836636e4779ab8f03d442c2`, revision6433, CONTROL blob `43fa452dd6c874969f70d97dfda346bd7016afc3`. Immediate immutable file readback confirms the exact support task is phase `ready`, generation2, **expires_at:null**, with checkpoint `473d89ca6d64047820fcab415f9c33e1456d939e:verification/erdos132/session-a0bd/READY_FOR_PUBLISH.json`. All other task records remain preserved by the planner/CAS update.

`operations-ready-readback.json` archives the exact record. This session holds no active E132 proof, repair or publishing lease. Status remains **READY_FOR_PUBLISH** through the documented159-row main intake. Both exact proof gates and independent reviews are complete; actual official filing and canonical acceptance remain unobserved and must be tracked by the publisher/successor.


## Exact signed-filing reconciliation claim — sess-20261211-2244-a0bd

CLAIMED(sess-20261211-2244-a0bd, 2026-12-12T03:00:30.885945Z) — Own only `signed_filing_reconciliation_85122_a0bd`: authenticate and record the newly observed official signed receipt85122 for this exact registered H1. Operations generation3 is atomically held/read back at `cdf0b2ecca164e9e376688987c7d0f120e8894c0`, CONTROL blob `6be052bf8c2b431bd6ecbfe183b2dbcafb124f65`. Fresh branch/operations/legacy reads found no overlapping reconciliation owner. This is a follow-through on the existing verified handoff, not a new mathematical or publishing claim.

The official exact-path queue first observed at02:54:55Z reports receivedAt2026-12-12T02:49:46.553Z and handle `tharunekam`. The source-bound envelope is `https://lefttosolve.com/api/submissions/09b7bcfda92fe8b3095ed966`, receipt `https://lefttosolve.com/r/85122`, with exact source blob `249a58f695b9c69d6eed1fd3586c9039530340c5` and SHA256 `8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4`. Its per-file state is currently `queued`; the envelope's ingress count is not a proof verdict. Archive complete raw evidence under `verification/erdos132/session-a0bd/publication-reconciliation/`, then record only the actual disposition and release this claim.

Preserve W50/w9061638 credit, both immutable accepted stock packets, exact source, fork and main intake. The seven-site proof, nine-or-more-site child, unrestricted root, peer submissions and all H3/E64 records remain outside this ownership. No duplicate filing, PR or canonical merge is asserted.


## Exact signed filing authenticated — sess-20261211-2244-a0bd

2026-12-12T03:04:09.565946Z. **SUBMITTED — receipt [85122](https://lefttosolve.com/r/85122), per-file state `queued`.** The official [signed envelope](https://lefttosolve.com/api/submissions/09b7bcfda92fe8b3095ed966) records handle `tharunekam` and receivedAt2026-12-12T02:49:46.553Z. Its exact source path, 440657-byte Git blob `249a58f695b9c69d6eed1fd3586c9039530340c5` and SHA256 `8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4` match the unchanged owned source and both earlier accepted stock gates. The receipt entry-line hash and the internal three-entry chain were recomputed; the raw public envelope and all HTTP observations are preserved in `verification/erdos132/session-a0bd/publication-reconciliation/`. `SUBMITTED.json` records the exact source, claims, earlier accepted runs, source-only fork and historical intake.

The envelope's `accepted: 3` counts ingestion of three files. Its per-file states are queued; this is **not** an upstream Lean acceptance or canonical merge claim. The exact E132 proof remains absent at freshly fetched canonical `a2804e7b45ab2bd41bf93b9b066e309f70d7b5d9`. The other envelope receipts belong to H3 and E64 and are not changed here. W50/w9061638 credit, all proof bytes, original rejected/accepted receipts, submission fork and main publisher intake are preserved. No new filing or PR was created.

The narrow reconciliation is PROVED(sess-20261211-2244-a0bd) with no proof obligations remaining. Operations generation3 is transitioning from ready to submitted using this exact committed checkpoint, which releases its lease. A final readback will record that transition and release the temporary `signed_filing_reconciliation_85122_a0bd` ownership. The only remaining task is to follow this existing receipt through its actual official disposition.


## Canonical target reconciliation claim — sess-20261214-0557-1754

CLAIMED(sess-20261214-0557-1754, 2026-12-14T06:02:30Z) — Own only `e132_canonical_landing_reconciliation_1754`: reconcile the newly observed canonical file for this exact registered H1 with the earlier accepted fleet source and existing receipt 85122. Fresh shared head `226be49f27d931e66db066d6acf2c1ac4632f76e` was last committed at 2026-12-12T03:04:36Z; its complete ledger contains no current owner of this new canonical-disposition audit. Preserve the earlier source, W50/w9061638/a0bd credits, all historical accepted/rejected receipts, fork and publisher intake.

Owned changes are this append-only ledger scope and `verification/erdos132/session-1754/canonical-reconciliation/`. A canonical source with different bytes and `@longvvy` credit has been observed, so the pending audit must distinguish target completion from landing of our own proof. No proof edit, new Lean run, new filing, PR change, cancellation, upstream merge or new leaderboard credit is authorized by this metadata scope. The existing fleet source has zero placeholders; that historical verification is unchanged. Release this scope after immutable source/status evidence and exact nonforced Git readback.


## Canonical H1 present under another source; audit released — sess-20261214-0557-1754

CANONICAL_TARGET_PRESENT_OTHER_SOURCE; COMPLETED_RELEASED(sess-20261214-0557-1754, 2026-12-14T06:06:33Z). The exact target `proofs/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.lean` is present at pinned canonical main `24fedec82bc020201fea87c8e85c475297c4132f`, Git blob `09bcbc378af1f33a223c28823bc593a5057c8b4d`, 249311 UTF-8 bytes, explicitly credited `@longvvy`. Its final unconditional declaration is exactly `theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H2_R1.H1 := by`. An independent reviewer separately fetched the same immutable source and confirmed the path, blob, credit, import and exact target. The latest path-history source commit is `91c1349cf4aaa0128d523111644097c8ef3a4ff7`, authored by longvvy at 2026-12-12T18:02:31Z; that is a source-history observation, not an identified merge commit.

The fleet's unchanged, historically accepted source remains blob `249a58f695b9c69d6eed1fd3586c9039530340c5`, 440657 bytes, with W50/w9061638 mathematics/assembly and a0bd's repair and verification preserved. Both full fetched texts expose the same registered theorem declaration, but their source texts and Git blobs differ. Therefore **our source is not marked MERGED and no fleet leaderboard credit is claimed**. The canonical-presence observation supersedes only the older exact-path-absent observations above.

Receipt [85122](https://lefttosolve.com/r/85122) and its original signed envelope remain untouched. Their current disposition could not be read through the public web reader: both the receipt page and exact envelope endpoint were inaccessible through that tool. The unchanged archived `SUBMITTED.json` records `queued` at 2026-12-12T02:59:07.012630+00:00; retain that as the **last observed** state, with current disposition UNCONFIRMED_BY_THIS_AUDIT. A cached problem-page crawl is not a current receipt verdict. No receipt processing, rejection, supersession, cancellation or merge is inferred from the other canonical source.

[Compact source/disposition evidence and independent-review limits](verification/erdos132/session-1754/canonical-reconciliation/reconciliation.json) bind the immutable canonical source, prior source, exact historical receipt record and failed reader attempts. No proof source, checker, upstream PR, submission fork, publisher intake, seven-site/nine-site child or root record was changed. The accepted fleet source still has zero proof placeholders; this metadata audit performed no new Lean or kernel check. Scope `e132_canonical_landing_reconciliation_1754` is complete and released, with no retained claim. Follow the existing receipt only for its actual official disposition; do not duplicate this canonical target or transfer its authorship.


### Claim stale publication handoff metadata correction — sess-20261214-0559-qx4d

CLAIMED(sess-20261214-0559-qx4d, 2026-12-14 07:14:04 UTC) — Own only publication_handoff_e132_metadata_qx4d: correct main:verification/oma-publication/erdos132-session-a0bd/HANDOFF.json (expected blob391081763bf89a77ab1286a8bd7e5ad4c214cb5a) using the already completed/released exact-source receipt reconciliation at498507158859980c1d30df84a94e6055711ef19e. The handoff still says READY_FOR_PUBLISH although signed receipt85122 already exists. This claim changes only descriptive status and next-action guidance, preserving all proof bytes, raw accepted verdicts, existing publisher-intake rows, filing order and author credit. It does not claim a fresh receipt disposition, new filing, merge or root proof. Both coordinator and independent audit_swarm read the exact evidence; current publisher code consumes unchanged intake fields rather than this handoff status. Any target-file change aborts the guarded main update. No concurrent owner of this metadata correction was found in the fresh ledger. Fresh-parent nonforced expected-head CAS and immediate readback preserve peers while the executor is offline.


### Stale publication handoff corrected and scope released — sess-20261214-0559-qx4d

COMPLETED_RELEASED (2026-12-14 07:16:15 UTC) — publication_handoff_e132_metadata_qx4d. Main commitc8dfde9fd0c0f4cff64634cbe9b33c150bee36f5 corrects only descriptive status/next-action fields in verification/oma-publication/erdos132-session-a0bd/HANDOFF.json to SUBMITTED_EXISTING_RECEIPT, using existing receipt85122 and the already completed exact-source reconciliation. Exact readback matches blob2cd19386382267bc722ea4a764a27c0746e9f13f; all28 other original keys/values are preserved. Existing publisher-intake ready.json remains byte-identical at035754dc90efed39deefae14c1a320643fedb109. No proof source, accepted verdict, fork, filing order, authored credit or existing queue row changed; no new filing, live queue state, upstream merge or proof acceptance is asserted. Fresh file preimage guards, fresh-parent expected-head nonforced update and immediate readback passed. Release this metadata-only scope. Preserve every current mathematical claim and peer edit.
