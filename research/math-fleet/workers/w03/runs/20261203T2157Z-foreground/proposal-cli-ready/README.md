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

Preparation included Python and Bash syntax checks, 17 offline guard cases, and an independent review. A local Git test also covered a fork branch five commits behind main. The previous shallow checkout could not fast-forward that branch. The current checkout pushed the exact reviewed proposal commit and verified its branch SHA in a disposable repository. See OFFLINE_REVIEW.json.

## Current recovery case

The prescribed branch is:

~~~text
tharunekam/open-math-agents
math-fleet/proposal/mo-474969-924dd6484693
~~~

Root's exact readback at **2026-12-03 22:32:46 UTC** found that branch at canonical commit **37eb90517bc40d91aab4112d53f71fa90b2eed4e**. GitHub.dev had created the branch, but its commit action failed at **22:32:02.198 UTC** and the remote head remained unchanged. The all-state PR search was still empty. This observation is context only: the command reads current state before acting.

The script handles three branch states:

| Observed state | Action |
| --- | --- |
| Branch absent | Prepare the one-file commit from newly fetched canonical main; normal push to the prescribed branch |
| Branch still at a verified canonical-history commit | Prepare from fresh canonical main; normal fast-forward push to that same existing branch |
| Branch contains exactly the reviewed proposal in one commit based on verified canonical history | Reuse that commit without a ref write |
| Any other branch contents, ancestry, or changed head | Stop; do not overwrite or create another branch |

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

PR_BODY.md is preserved verbatim from the immutable full-proof packet. It discloses the complete ordinary proof and standalone Lean verification, and leaves the community suitability decision to reviewers. The exact proposal and body hashes are pinned in the command.

The full proof remains preserved in [the foreground checkpoint](https://github.com/tharunekam/math-work/tree/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground).

## Guarded sequence

1. Confirm the existing CLI identity is tharunekam. Read all-state exact-head PRs and exact-ID/title searches. Any existing PR or incomplete/failed search stops the run.
2. Read the exact branch, verify the fork and push permission, and confirm Actions are disabled, as required by the current math-work fleet instructions. The script does not change repository settings.
3. Clone the full commit history of canonical main so Git can verify ancestry of an older fork branch. Blob filtering and sparse checkout limit file downloads. Read all four catalog inputs and run the canonical proposal validator plus author-specific validation.
4. Verify the target proposal/statement/proof paths are absent on the fetched base. Stage exactly one added JSON with the pinned blob hash.
5. Classify the existing branch as above. New proposal commits use fresh canonical main and the user's already configured Git identity. Confirm the committed bytes and clean local worktree before publication.
6. Reconcile PRs and branch again. If a push is needed, send the verified immutable commit with a normal push. Read back the exact branch SHA even if the push command timed out or failed.
7. Reconcile once more before one PR creation request. Pass explicit head, base, title, and body file; the CLI is not permitted to create a fork or push implicitly.
8. Read back the PR, author, title, head/base repositories, branch, commit, non-draft state, exact single added file, and blob hash. Compare the PR body to the pinned text, ignoring only surrounding whitespace. Recheck the remote branch SHA.

Existing Git identity/signing/credential configuration is reused. If it is unavailable, the command stops rather than creating or changing it.

## Stop and recovery behavior

Every external process has a finite deadline. No polling loop or automatic write retry exists. There is at most one normal push and one PR-creation request in an invocation.

A successful remote write whose client response was lost may be accepted only after its exact readback matches. An unreadable or differing readback stops the run. Keep the printed run directory and RESULT.json; reconcile it before considering another invocation. Do not infer that a timed-out operation failed.

The script never closes/reopens/edits an existing PR, changes fork main, dispatches workflows, changes repository permissions, creates authentication, or creates a recurring task.

A verified proposal PR is **not catalog admission, an official proof verdict, or a merge**. The independent vote, no-objection condition, and minimum 48-hour proposal interval remain. Statement review and official proof checking follow admission.

## Files

- publish-proposal.sh: portable Bash entry point.
- publish_proposal.py: bounded command sequence and readback guards.
- mo-474969.json: exact 1,669-byte proposal.
- PR_BODY.md: complete prepared PR description.
- OFFLINE_REVIEW.json: local verification and independent-review receipt.
- test_git_ancestry.py exercises the older-fork case with disposable local repositories. Run it with `python -B test_git_ancestry.py -v`.
- PACKET.json and SHA256SUMS: provenance and file integrity.

## Command documentation

The CLI's explicit --head suppresses implicit forking/pushing; --body-file preserves the prepared description. The API's --include returns the status needed to distinguish an authoritative 404 from an unreadable response. Sparse checkout uses explicit patterns.

- https://cli.github.com/manual/gh_pr_create
- https://cli.github.com/manual/gh_api
- https://git-scm.com/docs/git-push
- https://git-scm.com/docs/git-sparse-checkout
