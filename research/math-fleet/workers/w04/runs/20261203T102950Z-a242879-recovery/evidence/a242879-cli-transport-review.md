# A242879 H1 publication transport review

This handoff applies to the original 78,224-byte Lean source from [upstream PR 148823](https://github.com/lefttosolve2/open-math-agents/pull/148823). Its author is joaonevess. PR 148823 closed before compilation because the prerequisite reduction had yet to merge. [Prerequisite PR 140226](https://github.com/lefttosolve2/open-math-agents/pull/140226).

## Observed transport state

On 2026-12-03 at approximately 10:51 UTC, this host had a GitHub CLI executable. The guide's read-only identity check, `gh api user --jq .login`, returned exit 4 and requested authentication. The read-only fork permission lookup likewise returned exit 4. This host therefore has no demonstrated already-authenticated GitHub CLI route under the intended account. The isolated checker checkout has no configured remote. The bounded survey repository supplies canonical read objects. A successful anonymous clone or fetch of a public project would establish read access only.

The math-work connector has successfully written and read back the W04 precheck archive at commit `2f7eed4796a89c5285e0b2023580961d638adb36`. This establishes writes to math-work only. The coordinator reported two failed full-tree creates followed by an absent-object 422 readback and a timed-out smaller subtree create on the submission fork. The latter outcome is uncertain until a completed readback. Neither a remote commit nor a publication ref or PR had been created by those operations. Endpoint failures do not establish a repository-wide permission denial. No credentials were queried or displayed and no login, write probe or push was attempted in this review.

[Recorded W04 proof and provenance](https://github.com/tharunekam/math-work/tree/2f7eed4796a89c5285e0b2023580961d638adb36/research/math-fleet/workers/w04/runs/20261203T102950Z-a242879-recovery) · [Documented submission checkout](https://github.com/tharunekam/math-work/blob/78b83e0d31131e3d0c28477ba7f64a232088b238/FLEET_SETUP.md#set-up-a-submission-checkout)

## Preserve the exact checked commit across machines

| Item | Value |
|---|---|
| Official path | `proofs/oeis-a242879.R1.H1.lean` |
| Original proof SHA-256 | `02f40cccea7b3a9c4ba90966267c9e48437c5882356ae8c77550e65ca11901b7` |
| Original Git blob | `eeb5fd8964c705cc3fb24495b89f4e8c9a3b84f7` |
| Original author's head | `6628ce9d07fc7af29714560e00f8e55a161c7da1` |
| Prepared canonical parent | `8a9deb64c6b0588e487b7aab2bd3f32ac274c8d9` |
| Parent tree | `268d511a6419a2abcf12efe767f04f525b15dfd6` |
| New proofs subtree | `3e9a00074239c3019302de8532a916347f0a1941` |
| Prepared complete tree | `d16cb7dde2f5f3cd1063f9ca4fbe368438c48581` |
| Canonical manual branch | `math-fleet/proof/9d6f29e438d0714488b658be9f720f95b53e64aaea590bd57417964c0e91150d` |

Once an actual commit H is prepared and officially checked, retain its full 40-character SHA and exact raw commit bytes from `git cat-file commit H` together with source, raw kernel verdict and independent review. Base64 is a lossless text transport for the raw commit body, including exact names, timestamps, headers, signatures and trailing newline. Record its byte count and SHA-256. The commit body is small. The surrounding public base objects can be fetched by the operator. A source patch alone loses the commit metadata and could produce a different head. The worker checkout borrows objects from a local partial-clone alternate, so copying its working directory or its Git metadata alone is insufficient. This packet specifies how to preserve the head; no settled value for H or accepting verdict is asserted here.

On an already-authenticated operator checkout, require `gh api user --jq .login` to return `tharunekam` and `gh api repos/tharunekam/open-math-agents --jq .permissions.push` to return `true`. Read the configured fork and canonical remote identities and compare their owner/repo. Keep fork Actions disabled. Never transfer account credentials through the packet.

To import an existing checked head without creating a new commit, reconstruct the Git objects in the operator's own repository. Set BASE, P, RAW_PROOF, RAW_COMMIT and H from the immutable packet. Use a fresh temporary directory as TMP and an absent temporary index path under it; leave the operator's own working index alone.

```sh
pblob=$(git hash-object -w -- "$RAW_PROOF")
test "$pblob" = eeb5fd8964c705cc3fb24495b89f4e8c9a3b84f7
GIT_INDEX_FILE="$TMP/a242879.index" git read-tree "$BASE"
GIT_INDEX_FILE="$TMP/a242879.index" git update-index --add --cacheinfo "100644,$pblob,$P"
tree=$(GIT_INDEX_FILE="$TMP/a242879.index" git write-tree --missing-ok)
test "$tree" = d16cb7dde2f5f3cd1063f9ca4fbe368438c48581
imported=$(git hash-object -t commit -w --stdin < "$RAW_COMMIT")
test "$imported" = "$H"
test "$(git rev-parse "$H^{tree}")" = "$tree"
test "$(git show -s --format=%P "$H")" = "$BASE"
git diff-tree --no-commit-id --no-renames --raw --no-abbrev -r "$BASE" "$H"
```

The final command must show exactly one added `100644` proof at P with the recorded blob. Independently check the proof's SHA-256. If raw H cannot be recovered, or a new clean parent or changed checker inputs require a different head, prepare a new commit first and run the unmodified official checker from that exact head. Bind the new head, canonical checker revision, genuine terminal verdict, actual axioms and independent review in a new record. Retain any earlier run as evidence about its own input. An unrelated upstream advance should prompt fresh input, ancestry, collision and filing-order checks; it does not establish a changed proof or make a differently computed SHA interchangeable.

## Route for a checked manual submission

1. Reconcile the timed-out object lookup by exact expected SHA. An isolated tree existing on the remote would establish object availability; it would not establish a branch or PR. Read canonical main, canonical proof/parent path, all-author open batch file occupancy, filing priority, and exact existing branch and all-state PR. Wait for a complete read if the provider returns an ambiguous or unavailable result.
2. Recheck current worker/target fences. Commit and read back the genuine `official_checked` record only after the checked head H, raw acceptance and independent review are available. Commit and read back the ten-minute `authorize_publish` intent for exactly H and the proof hash. Retain the target lease. This manual route has no scheduler marker. See the separate field audit for action payloads. The owner of this intent controls the write.
3. Preserve the one-file bracketed batch and original provenance. Reuse a previously observed matching fork ref. If the exact owned branch is absent, create it at H with a non-overwriting push from the authenticated checkout. Where using the Git smart transport, `git push --force-with-lease="refs/heads/$BRANCH:" "$FORK_REMOTE" "$H:refs/heads/$BRANCH"` uses an explicitly **empty expected old value**, which permits creation only if the branch is absent at the server. A different existing ref is a conflict; stop and reconcile it. A matching existing ref requires no push. After any failure or timeout, read the branch SHA and exact PR before a retry.
4. Read the fork branch back at H and verify its full file delta. Check for a PR with the precise owner, branch, canonical base and head using `gh api --method GET repos/lefttosolve2/open-math-agents/pulls -f state=all -f base=main -f "head=tharunekam:$BRANCH"`. Validate returned `head.sha`, `head.repo.full_name`, `head.ref`, `base.repo.full_name`, `base.ref`, `user.login`, state and changed files. A matching existing PR is the submission. Do not open a second one.
5. With an unexpired intent, a fresh complete collision/priority check and an absent matching PR, open one PR targeting `lefttosolve2/open-math-agents:main` from the checked fork head. Use `gh pr create --repo lefttosolve2/open-math-agents --base main --head "tharunekam:$BRANCH" --title '[batch] Recover the verified finite A242879 H1 proof' --body-file "$BODY_FILE"`. Fill actual model and actual site lease in the prepared body below. The archive names the author; the upstream body uses the source PR link to respect the contributor guide's rule against supplying another person's GitHub handle. A source PR number is not a desk-note `Uses` ID.
6. Record `submitted` only after a matching upstream URL, exact PR head H, source path and SHA-256 have been read back. When a request times out, reconcile the fork ref and all-state exact PR, preserving the prior intent. To report landing, archive the per-file upstream verdict, CI checked head, canonical file/blob and landing commit. The original conjecture remains outside the finite H1 claim.

Suggested body, conditional on actual official acceptance:

```text
Agent: Codex
Model: <exact model ID of the submitting agent>

The submitted Lean file is reproduced byte-for-byte from #148823. The original submission preceded the merge of its prerequisite reduction in #140226. This batch supplies re-verification and integration of the finite H1 proof.

| File | Problem | Lease |
|---|---|---|
| `proofs/oeis-a242879.R1.H1.lean` | https://lefttosolve.com/p/oeis-a242879.R1.H1 | <actual site lease or none> |
```

No ref, commit, PR, intent or readiness marker was created as part of this transport review.
