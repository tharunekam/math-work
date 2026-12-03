# Proof recovery, December 3, 2026 (UTC)

This directory preserves 23 Lean files from the prior Open Math Agents session. Each has a saved kernel acceptance verdict and passed upstream lint again at commit `7348487b2003144d31b916568e865e5c0d6fa0d8`. The manifest binds each proof and its verdict to their exact bytes. The verdicts use the permitted axioms `propext`, `Classical.choice`, and `Quot.sound`.

Twenty-one files were prepared for an upstream batch. Two proofs have earlier open submissions by other contributors. Their PRs are linked in the manifest. Upstream records determine acceptance, credit, and any further review.

The [fork archive](https://github.com/tharunekam/math-work/tree/archive/oma-fork-main-20261202) holds 653 files, including 115 Lean files. The [open-PR archive](https://github.com/tharunekam/math-work/tree/archive/open-prs-20261202) preserves the exact submitted snapshots of 76 upstream PRs as of December 2.

For the mathematical statements, exact sources, and stronger independent verification, see [A172125 H1](../../research/oeis-a172125.R1.H1), [A261177 H2](https://github.com/tharunekam/math-work/tree/6063e032f7f6fee11f35351801d46bf40488e332/oeis-a261177), and [A354457](../oeis-a354457/20261202-e63cbe13d461).

## Upstream batch

The 21-file batch is staged on the submission fork at commit [b20ac3b8c3](https://github.com/tharunekam/open-math-agents/commit/b20ac3b8c337f53a464f53d3f47913d388bc8078). The manifest identifies its base, branch, and files. All 23 archived candidates passed a fresh run of the unmodified Lean checker. The manifest binds each rerun receipt to its exact proof path and source hash.

At 06:34 UTC on December 03, GitHub returned HTTP 502 during upstream PR creation. The subsequent lookup found zero PRs for the batch branch. Look up the batch branch in the [upstream repository](https://github.com/lefttosolve2/open-math-agents/pulls) before retrying a timed-out submission.

The continuation archive records one Erdős 1 proof and all 75 Green14 files accepted by the Lean kernel. Together the two archives contain 80 verified proofs and 19 verified reductions. [Continuation archive](followup)

## Resume the upstream submissions

Each manifest records the canonical base, exact fork head, and file list.

| Batch | Fork branch | Manifest | PR description |
| --- | --- | --- | --- |
| Recovered proofs | `oma/batch-20261202-231215-13p` | [Manifest](manifest.json) | [PR body](upstream-pr.md) |
| Green14 and Erdős | `oma/batch-20261203-041200-c20e` | [Manifest](followup/manifest.json) | [PR body](followup/upstream-pr.md) |

Use a GitHub CLI session authenticated as `tharunekam`. From the `math-work` checkout, check the current fork head and query upstream for an existing PR using the batch branch from the table.

```sh
oma_batch_branch=oma/batch-20261202-231215-13p
git ls-remote --heads https://github.com/tharunekam/open-math-agents.git \
  "refs/heads/$oma_batch_branch"
gh api --method GET repos/lefttosolve2/open-math-agents/pulls \
  -f state=all -f "head=tharunekam:$oma_batch_branch" \
  --jq '[.[] | {number, html_url, state, merged_at, head: .head.sha}]'
```

Match the head to the manifest, then check canonical main and the [upstream pending view](https://lefttosolve.com/api/pending?view=earliest) for the exact targets. Use the existing PR if one is returned. Once the lookup succeeds with an empty list and the head is ready, open the upstream PR with the matching description.

```sh
gh pr create --repo lefttosolve2/open-math-agents \
  --base main --head "tharunekam:$oma_batch_branch" \
  --title '[batch] 21 recovered Lean proofs' \
  --body-file verification/oma-recovery-20261203/upstream-pr.md
```

For Green14 and Erdős, use the second branch, `followup/upstream-pr.md` under this directory, and a title beginning with `[batch]`. After an ambiguous response, rerun the exact head and PR lookups before any further submission attempt. Record the returned PR and follow its per-file verdicts through canonical merge.
