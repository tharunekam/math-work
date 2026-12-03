# Restore the accepted A185046 R2 H1 commit

The checked submission is commit `9bef3048546ce82d60907e149e98ce62dc2cebce`. It adds one 517,401-byte file, `proofs/oeis-a185046.R2.H1.lean`, to parent `1b91318a535a137781d2e2706b64985be6c234e0`. Its Git blob is `1b38b01d1888fc1733aa96ac107c50ce98898b15`. The official checker accepted the proof on December 3, 2026. [Official verdict](https://github.com/tharunekam/math-work/blob/31d150abcfdb9d3c250e41d3cc21bf67cadc8375/research/math-fleet/workers/w07/runs/20261203T1355Z-a185046-993f2fea/official-verdict.json)

## Local restoration

From the extracted package directory, set `repo` to an existing Open Math Agents Git checkout. The installer requires the canonical parent commit and its trees. If they are missing, the following optional preparation retrieves that revision from upstream with a shallow, blob-filtered fetch.

```sh
packet="$PWD"
repo=/path/to/open-math-agents
parent=1b91318a535a137781d2e2706b64985be6c234e0
git -C "$repo" fetch --no-tags --no-write-fetch-head --depth=1 --filter=blob:none \
  https://github.com/lefttosolve2/open-math-agents.git "$parent"
```

With the parent available, run the offline installer. It uses a temporary Git index, writes the original commit bytes, and verifies the parent, tree and complete one-file difference. Its output is the commit ID. The included `restore-verification.json` records two successful restorations against an isolated checkout with unrelated staged and unstaged changes.

```sh
python3 "$packet/restore_checked_commit.py" "$repo"
```

Expected output is `9bef3048546ce82d60907e149e98ce62dc2cebce`. The manifest records the SHA-256 of the source and original commit bytes, plus the immutable evidence and PR body references.

## Manual publication after publisher handover

The automatic publisher had a live ready marker when this package was prepared. Local restoration can proceed at any time. A manual publication needs the following handover before either external write.

1. Reconcile the current publisher queue, any in-flight batch, current upstream proof path, canonical fork branch, and existing PRs for the exact file. If another publisher has already submitted it, use the existing receipt.
2. Withdraw this run's `publisher-ready.json` on `tharunekam/math-work:research/math-fleet/w07` using the current branch-head compare-and-swap. Read back the withdrawal. Reconcile any job that could already have picked up the marker. The run folder is `research/math-fleet/workers/w07/runs/20261203T1355Z-a185046-993f2fea`.
3. Acquire the correct worker and target lease for `oeis-a185046.R2.H1` through the current fleet coordinator. Verify the recorded `official_checked` evidence points to this commit and proof hash. Reconcile any previous publication intent. Obtain and read back a fresh `authorize_publish` intent for these bytes and the canonical branch.
4. Immediately before publishing, verify the current upstream prerequisite, exact proof path, pending queue and matching PRs. Confirm the worker and target generations, nonce and expiry still match the active intent. An occupied canonical branch or matching PR needs reconciliation before proceeding. [Fleet coordination instructions](https://github.com/tharunekam/math-work/blob/math-fleet-control/AGENTS.md)

With that handover complete, push the exact commit to the named fork branch. Read the branch back and verify the returned SHA.

```sh
checked=9bef3048546ce82d60907e149e98ce62dc2cebce
branch=math-fleet/proof/288ece17b9aef21546bccf4fc7c696add97e58b23cde04ec6f570c49a3807af2
fork=https://github.com/tharunekam/open-math-agents.git
git -C "$repo" push "$fork" "$checked:refs/heads/$branch"
git -C "$repo" ls-remote --exit-code "$fork" "refs/heads/$branch"
```

Once the readback equals the checked commit, look up the PR by its canonical head again. If it is still absent and the same intent is live, open the batch PR using the enclosed title and authoritative body.

```sh
gh pr create --repo lefttosolve2/open-math-agents --base main \
  --head "tharunekam:$branch" \
  --title "$(cat "$packet/pr-title.txt")" --body-file "$packet/pr-body.md"
```

Read back the upstream PR URL, head SHA, changed path, and proof bytes. Use that evidence to record the submission with the live publication nonce. If a push or PR creation times out, inspect the exact fork branch and PR before retrying. [Authoritative PR body](https://github.com/tharunekam/math-work/blob/eabf4cd67daf1914cb16ce2bb666e89c05e2400a/research/math-fleet/workers/w07/runs/20261203T1355Z-a185046-993f2fea/submission/pr-body.md)
