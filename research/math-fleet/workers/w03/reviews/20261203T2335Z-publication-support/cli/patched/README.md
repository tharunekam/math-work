# MO474969: ready CLI publication commands

Run this bundle in the user's existing Git/GitHub CLI environment. The script uses the existing authorized credentials; it does not configure authentication or inspect tokens.

## Publish

From this directory:

~~~sh
bash ./publish-proposal.sh --publish
~~~

To keep the new isolated checkout and readback receipts in a chosen parent directory:

~~~sh
bash ./publish-proposal.sh --publish --work-root ../mo474969-cli-runs
~~~

Without --publish, the script performs read-only remote reconciliation and local preparation, then stops before any push or PR creation:

~~~sh
bash ./publish-proposal.sh
~~~

If a previous PR creation returned an uncertain response, verify the exact existing open PR with remote reads only.

~~~sh
bash ./publish-proposal.sh --reconcile-pr
~~~

This mode checks the fork commit, its canonical parent, Git tree entry, PR metadata, body, file list and final branch head. Zero or multiple matches, a closed PR, or a readback mismatch stops the run. An empty response is insufficient evidence that an earlier create failed. The regular publication mode continues to stop on any pre-existing exact-branch PR.

Run the offline regressions with `python -B -m unittest discover -v`. The included tests use disposable file-protocol Git remotes and simulated GitHub responses. The receipt records the earlier guard review and the tests for this revision.

## Current recovery case

The prescribed branch is:

~~~text
tharunekam/open-math-agents
math-fleet/proposal/mo-474969-924dd6484693
~~~

The worker's committed recovery receipt records the fork branch at **2ea73a535e788be127010bbda053f92f0182dd10**, a single proposal commit on **37eb90517bc40d91aab4112d53f71fa90b2eed4e**. The coordinator's 23:50 UTC observation on December 3 still found no matching upstream PR. If fresh reads show that same proposal commit, the command reuses it without a ref write. [Worker recovery receipt](https://github.com/tharunekam/math-work/blob/d77715bd20c6b5e1c01c9419833882c50a0213e3/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/commit-recovery/PUBLISHED_REF.json)

The script handles the following branch states.

| Observed state | Action |
| --- | --- |
| Branch absent | Prepare the one-file commit from newly fetched canonical main; normal push to the prescribed branch |
| Branch still at a verified canonical-history commit | Prepare from fresh canonical main; normal fast-forward push to that same existing branch |
| Branch contains exactly the reviewed proposal in one commit based on verified canonical history | Reuse that commit without a ref write |
| An incompatible tree or ancestry, or a changed head detected during reconciliation | Stop and retain the observation |

There is **no force-push option** and no alternate branch name.

## Exact publication scope

Only this file may be added:

~~~text
content/proposals/mo-474969.json
~~~

Proposal SHA-256:

~~~text
924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9
~~~

Prescribed PR title:

~~~text
Problem proposal: A binomially weighted product inequality for factorial ratios
~~~

PR_BODY.md preserves the publication owner's recovery disclosure, including links to the exact Lean proof, proposed statement and kernel receipt. Its SHA-256 is `93795a4b185f13cae9b86dc7a50d6336a54df7bffe8e7b3fe0389becd5b72983`. Both PR creation and read-only recovery use this text. [Committed PR body](https://github.com/tharunekam/math-work/blob/d77715bd20c6b5e1c01c9419833882c50a0213e3/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/commit-recovery/UPSTREAM_PR_BODY.md)

The full proof remains preserved in [the foreground checkpoint](https://github.com/tharunekam/math-work/tree/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground).

## Guarded sequence

1. Confirm the existing CLI identity is tharunekam. Read all-state exact-head PRs and exact-ID/title searches. Any existing PR or incomplete/failed search stops the run.
2. Read the exact branch, verify the fork and push permission, and confirm Actions are disabled, as required by the current math-work fleet instructions. The script does not change repository settings.
3. Clone the full commit history of canonical main without tags. Use local Git ancestry checks for the fork head and its parent. Blob filtering and sparse checkout limit file downloads. Read all four catalog inputs and run the canonical proposal validator plus author-specific validation.
4. Verify the target proposal/statement/proof paths are absent on the fetched base. Stage exactly one added JSON with the pinned blob hash. Require the final Git tree entry to be a regular, non-executable file (100644).
5. Classify the existing branch as above. New proposal commits use fresh canonical main and the user's already configured Git identity. Confirm the committed bytes and clean local worktree before publication.
6. Reconcile PRs and branch again. If a push is needed, send the verified immutable commit with a normal push that disables following tags and recursive submodule pushes. Read back the exact branch SHA even if the push command timed out or failed.
7. Reconcile once more before one PR creation request. Pass explicit head, base, title, and body file; the CLI is not permitted to create a fork or push implicitly.
8. Read back the PR, author, title, head/base repositories, branch, commit, non-draft state, exact single added file, and blob hash. Compare the PR body to the pinned text, ignoring only surrounding whitespace. Recheck the remote branch SHA.

Existing Git identity/signing/credential configuration is reused. If it is unavailable, the command stops rather than creating or changing it.

## Stop and recovery behavior

Every external process has a finite deadline. No polling loop or automatic write retry exists. There is at most one normal push and one PR-creation request in an invocation.

The active publisher must retain exclusive ownership of the prescribed branch. Between the last ref read and the push, another writer could delete the branch or move it to another ancestor of the prepared commit. A normal push can then recreate or fast-forward it. Git rejects a divergent head. The after-push check only proves which commit the branch held when it was read. The final PR check likewise reports the observed head after creation. A later head change can invalidate that observation.

A successful remote write whose client response was lost may be accepted only after its exact readback matches. An unreadable or differing readback stops the run. Keep the printed run directory and RESULT.json; reconcile it before considering another invocation. Do not infer that a timed-out operation failed.

The script never closes/reopens/edits an existing PR, changes fork main, dispatches workflows, changes repository permissions, creates authentication, or creates a recurring task.

The [community proposal rules](https://lefttosolve.com/propose) require a valid single-file proposal, three eligible independent approvals of the current version, no qualifying objection, at least 48 hours open, and no maintainer hold. Reviewers assess whether the problem is genuinely open and suitable for research. The proposal discloses the complete proof for that decision. After admission, a person reviews the formal statement before the separate proof-checking sequence.

## Files

- publish-proposal.sh: portable Bash entry point.
- publish_proposal.py: bounded command sequence and readback guards.
- mo-474969.json: exact 1,669-byte proposal.
- PR_BODY.md: complete prepared PR description.
- OFFLINE_REVIEW.json: local verification and independent-review receipt.
- test_git_ancestry.py exercises the older-fork case with disposable local repositories. Run it with `python -B test_git_ancestry.py -v`.
- test_publication_recovery.py exercises Git entry types, side-effect-free ref scope, ancestry, failed-write readback and read-only PR recovery.
- PACKET.json and SHA256SUMS: provenance and file integrity.

## Command documentation

The CLI's explicit --head suppresses implicit forking/pushing; --body-file preserves the prepared description. The API's --include returns the status needed to distinguish an authoritative 404 from an unreadable response. Sparse checkout uses explicit patterns.

- https://cli.github.com/manual/gh_pr_create
- https://cli.github.com/manual/gh_api
- https://git-scm.com/docs/git-push
- https://git-scm.com/docs/git-sparse-checkout
