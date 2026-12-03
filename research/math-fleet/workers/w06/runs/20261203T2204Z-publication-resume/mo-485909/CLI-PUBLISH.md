# MO485909: publish the checked statement/proof pair

This packet contains a complete counterexample at p = 2. **Both exact publication commits passed the unmodified official checker in [run 47214418575](https://github.com/tharunekam/math-work/actions/runs/47214418575).** The [raw accepted receipt](receipts/mo-485909-official-accepted.json) and [independent receipt review](independent-receipt-review.json) are included. The offline validator passed after checking the bundle, exact file hashes, commit identities, and these fresh receipts. Upstream publication and human translation acceptance are separate from this completed verification.

## Exact objects

| Item | Value |
| --- | --- |
| Upstream base | `37eb90517bc40d91aab4112d53f71fa90b2eed4e` |
| Statement commit | `a55c1f538e11fb2bc6715b4f2e68fd67f8710dea` |
| Proof commit / intended fork tip | `9f81f3dcff6dc3a1d520c0809c51ea97ff6689d5` |
| Fork branch | `math-fleet/proof/ef0c3cd8ecd5255c53cbe44e401b35b1305c177d5caf7f993ec915f9ae6a78b3` |
| Bundle ref | `refs/heads/mo-485909-publication` |
| Bundle SHA-256 | `0b2b898a6d2fe6bcb6652cf5b55b148e131cad2c615c4e829f18e1dda449eca8` |
| Statement SHA-256 | `1892f3db049a26fce19a8ad73629a66e8f765e40f0faa23653a98b4b96e6d9cd` |
| Proof SHA-256 | `bd1919e844db344c72c4aa83a86deedcd66d4cee4c2c206b7392c433757a16eb` |

The statement commit adds only `statements/mo-485909.lean`. The proof commit adds only `proofs/mo-485909.lean`, with the statement commit as its parent. Preserve these exact objects. Rebasing or recreating either commit requires a fresh exact-head checker receipt and publication authorization.

## 1. Acquire ownership and reconcile prior submissions

Use the [original coordinator](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/tools/COORDINATION.md) and [operating protocol](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/docs/OPERATING_PROTOCOL.md). After the preparing run releases its leases, acquire a **new w06 worker lease and a new `mo-485909` target lease** with a fresh run ID. Read the current control branch, use its actual generations and CAS head, and keep both leases alive. The preparing run's recorded generations are not authorization for a later publisher. Do not take over a live lease or an unresolved publication intent.

Check current filing priority for **both** paths, the canonical fork branch, all-state target PRs, and any site receipts. Reconcile an existing submission before attempting a new one. The earlier empty priority observation is historical evidence only. This is a paired submission: **do not create a `publisher-ready.json` proof-only marker** and do not send the proof separately before its statement lands.

## 2. Import and verify the exact bundle

Run these commands in a fresh parent directory on an authenticated CLI. They prepare a local checkout; no push or PR is performed here.

```bash
set -euo pipefail
git clone --depth=1 --single-branch --branch research/math-fleet/w06 \
  https://github.com/tharunekam/math-work.git math-work
math_packet="$PWD/math-work/research/math-fleet/workers/w06/runs/20261203T2204Z-publication-resume/mo-485909"
math_branch='math-fleet/proof/ef0c3cd8ecd5255c53cbe44e401b35b1305c177d5caf7f993ec915f9ae6a78b3'
math_head='9f81f3dcff6dc3a1d520c0809c51ea97ff6689d5'
math_base='37eb90517bc40d91aab4112d53f71fa90b2eed4e'
git clone --filter=blob:none --no-checkout --depth=1 --single-branch --branch main \
  https://github.com/lefttosolve2/open-math-agents.git mo485909-publish
git -C mo485909-publish fetch --no-tags --depth=1 origin "$math_base"
git -C mo485909-publish bundle verify "$math_packet/mo-485909-publication.bundle"
git -C mo485909-publish fetch "$math_packet/mo-485909-publication.bundle" \
  "refs/heads/mo-485909-publication:refs/heads/$math_branch"
test "$(git -C mo485909-publish rev-parse "$math_branch")" = "$math_head"
python3 "$math_packet/verify-publication.py" --repository "$PWD/mo485909-publish"
git -C mo485909-publish diff-tree --no-renames --no-commit-id --name-status \
  -r "$math_base" "$math_head"
```

Expected diff: precisely the two additions listed above. The validator checks source hashes, raw commit objects, parents, trees, bundle contents, the two-file allowlist, and the archived fresh official receipt. It performs no network requests and does not change the supplied checkout or its index. It establishes consistency of the preserved evidence; verify the linked workflow's actual successful outcome as well.

Before publication, inspect current upstream main for both paths and refresh filing priority. If either path has landed or another author has earlier priority, reconcile through the coordinator instead of duplicating it. Use the current `PR-BODY.md`, which must name the fresh accepted head and receipt. It includes the prior-art qualification and the exact translation scope.

## 3. Authorize, push, and open one batch PR

Record the fresh accepted receipt and independent exact-byte review through the original coordinator, then obtain **`authorize_publish` for the exact head `9f81f3dcff6dc3a1d520c0809c51ea97ff6689d5`**, the proof SHA-256 above, and the canonical branch above. CAS the proposal and read it back. Keep its nonce, current worker/target generations, and deadline; recheck this fence immediately before each write. Authorization expires within ten minutes and does not outlive the leases.

The following read commands establish the current fork ref and any existing PR. Use the resulting evidence in the coordinator reconciliation; an empty result must come from a successful read.

```bash
git -C mo485909-publish remote add fork https://github.com/tharunekam/open-math-agents.git
git -C mo485909-publish ls-remote --heads fork "refs/heads/$math_branch"
gh api -X GET repos/lefttosolve2/open-math-agents/pulls \
  -f "head=tharunekam:$math_branch" -f base=main -f state=all --paginate \
  --jq '.[] | {number,html_url,state,merged_at,head_sha:.head.sha}'
```

Only with a live authorization, an absent canonical ref (or its exact matching tip), and no existing submission requiring reconciliation:

```bash
git -C mo485909-publish push fork "$math_head:refs/heads/$math_branch"
git -C mo485909-publish ls-remote --heads fork "refs/heads/$math_branch"
gh pr create --repo lefttosolve2/open-math-agents --base main \
  --head "tharunekam:$math_branch" \
  --title '[batch] MO485909: complete p=2 counterexample to b.a.u. plus L2 implying a.u.' \
  --body-file "$math_packet/PR-BODY.md"
```

Do not force-push a different tip. If push or PR creation times out, **repeat the read commands before any retry**. Record a matching PR through `reconcile_publish`/`submitted` using the original nonce as required by the coordinator; obtain a fresh authorization when the old one expires. A 502 response alone does not establish that creation failed.

## 4. Record actual upstream completion

Keep the observed PR URL. Inspect its checks and actual merge, then fetch upstream main and verify both file hashes before recording acceptance:

```bash
gh pr view "$math_pr_url" --repo lefttosolve2/open-math-agents \
  --json url,state,mergedAt,mergeCommit,headRefOid,statusCheckRollup
git -C mo485909-publish fetch --no-tags origin \
  refs/heads/main:refs/remotes/origin/main
git -C mo485909-publish show origin/main:statements/mo-485909.lean | sha256sum
git -C mo485909-publish show origin/main:proofs/mo-485909.lean | sha256sum
```

Set `math_pr_url` to the actual observed PR URL, including after timeout reconciliation. Use the original coordinator's `observe_acceptance` with the successful upstream check, matching merge and exact file evidence. Preserve the new receipt on the w06 branch. Do not mark the whole problem accepted from a statement-only landing, a queued receipt, or the local checker alone. Human translation review and any subsequent credit hold remain upstream decisions; this packet claims no cash prize or historical first discovery.
