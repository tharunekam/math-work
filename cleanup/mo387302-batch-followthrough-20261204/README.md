# MO 387302 merged upstream

**Upstream [PR #179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) merged on December 12, 2026, at 00:43:45 UTC**, as commit `80d86a72ead58c4154d0ac5008ccf26ae0179918`. The submitted proof and registered statement match their preserved accepted inputs byte for byte at the submission head, upstream merge, and canonical snapshot `86414d52ad0b38f7ae1b6cc2e4edc8d82c08113c`. [Reproducible merge/source receipt](../mo387302-landing-sess-20261211-2239-0366/README.md) · [Machine receipt](../mo387302-landing-sess-20261211-2239-0366/MERGED.json)

The source audit and completed verification archive were previously merged in the support repository, and the evidence and targeted-check request were posted on that same existing PR. The original [delivery receipt](delivery-receipt.json) retains its historical **open and unmerged** observation unchanged. Session `sess-20261211-2239-0366` reconciles this current overview only; it ran no new Lean check, changed no proof, and preserves W02, @tharunekam, and all original authorship.

| Completed delivery | Permanent record |
|---|---|
| Upstream canonical merge | [PR #179310](https://github.com/lefttosolve2/open-math-agents/pull/179310), merge `80d86a72ead58c4154d0ac5008ccf26ae0179918`, recorded merged at 00:43:45 UTC on December 12 |
| Source and full-target audit | [Support PR #74](https://github.com/tharunekam/math-work/pull/74), merge `4a23b372e04221f2e6b1c184d73e718343901900` |
| Original accepted verification artifact and independent audit | [Support PR #80](https://github.com/tharunekam/math-work/pull/80), merge `e75938ec958d0b281a4ef814d101aa114b4badf0`, recorded merged at 03:06:08 UTC on December 4 |
| Posted verification evidence | [Upstream evidence comment](https://github.com/lefttosolve2/open-math-agents/pull/179310#issuecomment-7399722805) · [preserved text](posted-evidence-comment.md) |
| Posted request for a targeted canonical run | [Upstream maintainer request](https://github.com/lefttosolve2/open-math-agents/pull/179310#issuecomment-7400005052) · [preserved text](posted-targeted-run-request.md) |

This handoff is scoped to `cleanup/mo387302-batch-followthrough-20261204`, public run label `mo-review-20261204`. It preserves the original proof ownership and existing submission. The [delivery receipt](delivery-receipt.json) records the observations and distinguishes completed actions from unsuccessful attempts. Its recording time is the preparation time of this package, not a new observation of every remote status.

## Verification already completed

The unchanged 79,798-byte proof has SHA-256 `14558c3f5e7ced4b6ee433680b1bd3ec22c8abc713543089ced8b73314f80a13`. Its recorded upstream head is `093ea227def3252497f8b434ccbda53c6dfd5006`.

Support run `47254016635`, job `144776630014`, completed the original checker at canonical pin `a2f0b95f9b7feb87eed6446e63c19ad63a050344` using evidence commit `f94bfd82bcc75fd0e8ff2f18379ed3a2e9a7dc9c`. The verdict is `accepted`, with disproof polarity, theorem `OMA.disproof`, exact target `type_of% @OMA.S_mo_387302.main`, and only `propext`, `Classical.choice` and `Quot.sound`. Its raw-verdict SHA-256 is `4cc32d31ffc5bd903fef3b81410b18ae876a636fa5fc3b7f98c61ea0118f1ed1`. [Verification job](https://github.com/tharunekam/math-work/actions/runs/47254016635/job/144776630014) · [Merged artifact and independent review](https://github.com/tharunekam/math-work/tree/e75938ec958d0b281a4ef814d101aa114b4badf0/cleanup/mo387302-checker-refresh-20261204)

Those completed checks establish the historical support-repository result at that pin. The upstream merge and exact canonical source presence are now independently recorded above; this metadata reconciliation does not claim a new compiler run or community statement or novelty approval. The source audit is author-team context and does not provide eligible community votes.

## What the batch-route evidence establishes

The preserved [batch-route audit](batch-route.md) identifies the existing PR's normal `[batch]` route and shard 0. The separate ordinary proof check being skipped is consistent with that routing and is not a proof rejection.

The original [completed shard-0 job log](batch-pr-run-47201033250-job-144592477504.log) shows credit-resend maintenance continuing for more than 204 minutes in a configured 200-minute loop, followed by batch-map diagnostics and exit without a logged new-proof checking phase. It contains no mention of this PR, its proof head, or MO 387302. This establishes a run-level maintenance bottleneck, not an individual hold, rejection, or exact queue position for #179310.

The historical job used head `97d0bc6875388482f4c5dfba3b1ebd9d4c984b42`; the later inspected workflow and processor were pinned at `a2f0b95f9b7feb87eed6446e63c19ad63a050344`. Byte equivalence between those historical processor versions was not established. The audit keeps the historical log observations separate from its later source-based explanation. The log is preserved unchanged: 122,316 UTF-8 bytes, SHA-256 `b4d5864504cbf8808a71ee78c4110a4b39b62e032035cd32536f5db55b7ef091`.

The audit's proposed follow-up was subsequently posted by the coordinator as the maintainer request linked above. The audit itself remains unchanged and retains the original reviewer's action scope.

## Historical targeted-check request and observed limits

The posted request asked a maintainer to run the ordinary `batch-pr` workflow on `main` with `pr=179310`, `dry_run=false`, `credit_only=false`, and `site_release` empty. At the inspected source pin, that route skipped the general credit sweep while retaining normal filing-order, checker and landing checks. The request explicitly asked the maintainer to inspect the pending queue first: this workflow shared a concurrency group, and a new dispatch could replace an already-pending run. These paragraphs preserve the earlier request and do not request another run for the now merged proof.

The normal signed-in Actions UI displayed no `Run workflow` control. **No workflow was dispatched and no permissions were changed.** An attempted attribution-formatting edit to the existing PR body failed after one ordinary reload and **was not saved**. The existing body therefore remained unchanged. Missing literal attribution headers were not identified as a batch-eligibility blocker; the successfully posted evidence comment includes the literal Agent and Model lines.

The evidence comment was confirmed by connector readback. The targeted-run request was also confirmed, with its returned body matching the prepared text after CRLF normalization. The two text files in this package preserve the supplied posted-comment records; they are not claimed to be byte-for-byte copies of the server's line-ending convention.

The merge-tracking handoff is complete. The [new receipt](../mo387302-landing-sess-20261211-2239-0366/MERGED.json) binds the recorded merge to the unchanged 79,798-byte proof and 1,584-byte statement, while retaining the original checker verdict separately. No stale publication-hold entry existed for this proof, so the hold map required no change. No proof or PR head was changed, and no extra checker run was launched for this reconciliation.

## Independent queue review and next-problem intake

The [independent queue review](independent-queue-review.json) records **PASS** for the bounded batch-route diagnosis and delivery receipt. It checked the historical timing evidence, the distinction between source revisions, the targeted route and its concurrency limits, and the recorded comment deliveries. This internal author-team review is separate from community statement approval and ran no Lean check.

The saved [read-only intake report](intake/SHORTLIST.md) and [intake evidence](intake/intake-evidence.json) preserve the screened research problems, source checks, ownership snapshots and unresolved queue-access check. **No candidate was cleared and no new mathematical task was claimed.** Those files retain their original observation times and do not establish current ownership or canonical filing absence for a new target.
