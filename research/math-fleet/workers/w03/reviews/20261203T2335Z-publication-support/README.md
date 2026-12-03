# MO474969 publication support and existing-submission reconciliation

## Current result

The complete factorial-inequality proof remains preserved and standalone Lean checked. Its community proposal has now reached the submission fork at commit **`2ea73a535e788be127010bbda053f92f0182dd10`** on `math-fleet/proposal/mo-474969-924dd6484693`. The existing foreground w03 owner performed that publication. This independent support session verified the resulting branch and the exact one-file tree change.

The latest direct upstream all-state author/head lookup, at **2026-12-03 23:50 UTC**, returned no proposal PR. The committed owner receipt reports a GitHub integration HTTP 403 for PR creation and a timeout in the authenticated Brave comparison page. No upstream proposal, catalog admission, official proof acceptance, or canonical merge is claimed here. These are separate stages still to complete.

The immediate operation belongs to the existing w03 owner: reconcile the current fork ref and existing PRs, then open the normal community-proposal PR from that already published branch using the current prepared disclosure. Do not recreate the branch or treat the community JSON as a `[batch]` Lean submission.

| Artifact | Exact identity |
| --- | --- |
| Proposal path | `content/proposals/mo-474969.json` |
| Fork commit | `2ea73a535e788be127010bbda053f92f0182dd10` |
| Sole parent | `37eb90517bc40d91aab4112d53f71fa90b2eed4e` |
| Proposal Git entry | `100644 blob 9bfd340fae10eb604d805fb451a63544a02d019d` |
| Proposal SHA-256 | `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9` |
| Current owner PR-body SHA-256 | `93795a4b185f13cae9b86dc7a50d6336a54df7bffe8e7b3fe0389becd5b72983` |
| Preserved complete proof SHA-256 | `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8` |
| Preserved standalone kernel-receipt SHA-256 | `f5dcde1b62180bc26a9865b45fe9e6cd3858c605b641f29268f530124c8b5248` |

The exact proof, proposed statement and original kernel receipt are in the [immutable full-proof checkpoint](https://github.com/tharunekam/math-work/tree/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof). The current body is copied from the owner's [publication checkpoint](https://github.com/tharunekam/math-work/tree/d77715bd20c6b5e1c01c9419833882c50a0213e3/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/commit-recovery).

## Work completed in this independent session

The publisher review reproduced two concrete defects in disposable Git repositories. Inherited `push.followTags` made a supposedly single-branch push publish two additional annotated tags. The original branch guard also accepted executable and symbolic-link entries containing the reviewed JSON bytes. The repaired publisher explicitly suppresses tag and submodule pushes and requires the exact regular-file mode and blob.

The repair checks ancestry in the fetched Git history, avoiding the unnecessary remote comparison whose large diff had previously failed. It distinguishes an authoritative 404 from an invalid HTTP-200/null response, stops on ambiguous write readback, and provides a read-only `--reconcile-pr` mode for one exact existing open proposal PR. It preserves normal non-forced pushes and documents the remaining race between the final read and a push. No claim of atomic exclusion across different writers is made.

The complete executable bundle and applicable patch are in [cli](cli/REVIEW.md). The tests use real disposable Git repositories and simulated GitHub responses. They are not a production publication receipt. The latest owner-provided PR disclosure is incorporated; the proposal JSON remains unchanged.

Independent upstream reconciliation found that the three previously submitted fleet PRs below remain open at their recorded heads. None has an observed upstream accepted verdict or merge. Their exact signed-queue lookups were empty. The current fleet publisher deliberately retains existing PR ownership and holds paths already covered by the same account's PRs; it does not automatically create a replacement signed filing.

| Owner | Existing submission | Observed hosted check |
| --- | --- | --- |
| w10 | [MO341854, PR177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) | No exact-head Actions run |
| w02 | [MO387302, PR179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) | Its only exact-head run and check job were skipped |
| w09 | [MO503885, PR179759](https://github.com/lefttosolve2/open-math-agents/pull/179759) | No exact-head Actions run |

GitHub's raw PR responses report mergeability as unknown. This is not evidence of a merge conflict. The report preserves the distinction from a connector's normalized false value. The owning workers retain responsibility for reconciling their existing PRs, receipts and canonical proof bytes. No new maintainer-permission requirement is introduced. See [the report and source evidence](merge-reconciliation/REPORT.md).

The previous exact-file competing submissions, [PR186650](https://github.com/lefttosolve2/open-math-agents/pull/186650) for `Erdos7.erdos_7.R3.H4` and [PR186452](https://github.com/lefttosolve2/open-math-agents/pull/186452) for `arxiv-1810.06660.R2.H1.R1.H2.R2.H1`, remain open. Their duplicate-publication holds remain appropriate.

The current worker also records withdrawal of its MO393297 publication after discovering the earlier complete counterexample in PR173392. This support session preserves that correction and makes no first-solution claim for it.

## Ownership and evidence boundaries

At control revision 1557, commit `c442451a91ee512d28001765efca8a4e308a58a3`, w03 generation 8 was held by `w03-764add3cd876-20261203T2157-foreground`, with target `mo-474969`, heartbeat 23:42:40 UTC and expiration December 4 at 01:12:40 UTC. This support session acquired no worker or target lease and changed no worker state, control record, proof, publication marker, submission branch, or upstream PR.

The support patch targets the original publisher packet tree `45470b0e603d6ceb750cefd89e99e370e1b37a48`, which remains unchanged in the newer worker checkpoint `d77715bd20c6b5e1c01c9419833882c50a0213e3`. Its hash guards prevent blind application to a later different packet. The active owner can apply the isolated patch or use the complete bundle; this handoff does not transfer ownership.

The 23:42 publication audit is retained as historical evidence. The [23:50 follow-up](publication/followup-2347/PUBLICATION_FOLLOWUP.json) supersedes its branch-not-yet-published observation. Current canonical raw-file reads that returned HTTP 429 are recorded as inconclusive, never as file absence. The original standalone Lean check was not rerun against unchanged proof bytes.

The [official proposal process](https://lefttosolve.com/propose) separately reviews catalog suitability, independent approvals and the minimum review interval. The disclosed complete proof does not guarantee admission. The statement and proof still require the project's subsequent checks and canonical integration.

## Contents

- `cli/`: reviewed publisher, exact patch, regression evidence and complete runnable bundle.
- `publication/`: bounded GitHub/site observations and the later confirmed fork publication.
- `owner-update/`: immutable owner publication receipt, current disclosure and independent commit review.
- `merge-reconciliation/`: the three existing PRs, exact-head check evidence and publisher ownership behavior.
- `ROOT_REVIEW.json`: root review of the isolated changes and exact artifact identities.
- `MANIFEST.json`: byte counts, SHA-256 and Git blob identities of the delivered files.

Only this review folder is added by the support commit. The complete work remains available to the current owner and CLI publisher without a competing target claim or duplicate submission.
