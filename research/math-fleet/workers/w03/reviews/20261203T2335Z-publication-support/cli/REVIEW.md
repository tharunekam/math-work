# Independent review of the MO474969 proposal publisher

The original packet passed its checksums and included ancestry test. It also accepted two incorrect Git entry types and could push annotated tags along with the proposal branch. Both failures reproduced with disposable Git repositories. The accompanying patch fixes those defects, removes an unnecessary remote ancestry comparison, and adds read-only verification for an already open exact proposal PR. The patch now pins the publication owner's updated PR body, which links the three verification artifacts. The patched packet passed 12 offline test methods, including the bundled ancestry test. GitHub PR responses were simulated. The only ref updates during testing were in disposable local repositories.

## Exact scope and inputs

| Item | Value |
| --- | --- |
| Reviewed worker commit | `fd56654fddaeb34fd48d4ef97711f07373f92ada` |
| Packet tree | `45470b0e603d6ceb750cefd89e99e370e1b37a48` |
| Original publisher Git blob | `e116c9e7e11b18978b95b2f09b9e4520ec6f2ec4` |
| Original publisher SHA-256 | `cd650f3836ef7cad8fc31ed22da4cd3bbc63ecdd905d07bda4709e4413aff0e4` |
| Patched publisher SHA-256 | `0483b70c5c616a867057df9c918c4f286818838dc2fd80237f29145251aefc77` |
| Patch SHA-256 | `d1418fb127f2af8efaf7da0522ef1fb730448119a95a609b873dab10f84d708a` |
| Proposal | `content/proposals/mo-474969.json`, 1,669 bytes, mode `100644`, blob `9bfd340fae10eb604d805fb451a63544a02d019d` |
| Proposal SHA-256 | `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9` |
| PR body | 2,268 bytes, Git blob `d626dcd81b4375ce7325faeeab26a98a82f38547`, SHA-256 `93795a4b185f13cae9b86dc7a50d6336a54df7bffe8e7b3fe0389becd5b72983` |
| Prescribed head | `tharunekam/open-math-agents:math-fleet/proposal/mo-474969-924dd6484693` |
| Intended base | `lefttosolve2/open-math-agents:main` |
| Preserved canonical validator snapshot | `37eb90517bc40d91aab4112d53f71fa90b2eed4e` |

The launcher calls the colocated Python file and forwards its arguments. The original manifest's eight checksums passed. I compared the PR body to the source blob at worker commit `816d8f722f5e6c597f2baff932e52a7037374f77` and the proposal to the source blob at `2871acf53544b5a8deac1c21bb2a7f594f24d762`. The patch preserves the proposal JSON and launcher byte for byte. It replaces the original PR body with the current owner's 2,268-byte disclosure from worker commit `d77715bd20c6b5e1c01c9419833882c50a0213e3`. I verified the local body against the immutable Git blob. It adds direct links to the Lean proof, proposed statement and kernel receipt. [Owner's intended PR body](https://github.com/tharunekam/math-work/blob/d77715bd20c6b5e1c01c9419833882c50a0213e3/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/commit-recovery/UPSTREAM_PR_BODY.md)

## Findings and corrections

| Finding in original publisher | Evidence and correction |
| --- | --- |
| Lines 407–409 allowed the user's `push.followTags` setting to publish other refs. The clone on lines 197–200 could import canonical annotated tags. | With the setting enabled, the production push command created the prescribed branch, an upstream tag and a local annotated tag on the disposable fork. The original success receipt missed both extra refs. The patched clone skips tags, the existing fork fetch already skips tags, and push explicitly disables tag following and recursive submodule pushes. A regression injects a reachable tag after cloning and asserts the fork contains exactly one ref. [Git push documentation](https://git-scm.com/docs/git-push) |
| Lines 264–268 and 372–377 checked the path and blob without checking the Git tree mode. | The original workflow proceeded through simulated PR creation for a `100755` executable and a `120000` symbolic link with the identical reviewed blob. The patch checks the entire `ls-tree` entry on new and reused commits. Both test cases now stop before a write. |
| Lines 235–246 depended on a GitHub commit comparison even though the full canonical history was already local. | A repository, network, or diff-generation error could block a legitimate older branch. The coordinator separately reported a 422 diff-generation failure on a real canonical comparison. The patch checks ancestry locally. Exit 0 proves ancestry, exit 1 takes the non-ancestor path, and every other outcome stops. Tests cover an older canonical head, a matching proposal on that head, a divergent parent, and command failure. |
| Lines 220–224 correctly stopped at an existing exact-branch PR but supplied no independently verified recovery receipt. | New `--reconcile-pr` reads the all-state exact-head list, the fork ref, the canonical and proposal commits, and the PR. It verifies the current open non-draft PR, account, repositories, refs, head, title, body, canonical number and URL, single added file, and Git entry mode/blob. It reads the branch again at the end. Normal publish still stops on existing exact-head PRs. Read-only recovery performs no commit, push, or PR creation and records the proposal parent separately from the observed upstream main. |
| A malformed ref read with HTTP 200 and JSON null could be interpreted as branch absence. A malformed post-write response could fail without a structured stop receipt. | The patched API parser distinguishes HTTP 200/null from the authoritative HTTP 404 path. The final checks validate nullable author, refs, and body. Lost-response recovery distinguishes an observed exact PR after an uncertain creation response from a confirmed CLI creation. |

## Ownership, races and uncertain writes

The active w03 owner retains exclusive publication responsibility. No review step updated worker state or shared coordination. No GitHub write, PR, external vote, browser action, signing-key use, or production publisher invocation occurred.

The final API ref read and normal Git push are separate operations. A divergent ref is rejected. A branch deleted between the two operations can be recreated, and a move to another ancestor of the prepared commit can still fast-forward. We reproduced divergence refusal and deletion/recreation with real Git. A matching post-push read proves the observed final head and cannot determine all intervening states. The patch preserves normal non-forced publication and documents that residual race. Pre-creation and post-creation PR reads likewise cannot freeze all future branch changes. An exact head that changes while creating a PR may leave an existing PR with unexpected content requiring owner review.

The publication path issues at most one push and one PR-create command per invocation. A timeout is followed by exact readback. The tests exercise lost push and create responses whose changes are visible, a mismatched push readback that blocks all PR creation, and a zero-result PR readback after an uncertain creation that stops without retry. Waiting or another run may reveal a delayed PR. Read-only recovery verifies an exact existing PR in that case. The GitHub index can lag an alternate-head PR with the same target. Stronger claims of cross-writer exclusivity or exhaustive duplicate absence would exceed these checks.

## Source and admission

The source identifies Pablo Spiga and July 13, 2024. I matched the integer constraints, factorials, binomial exponents, product bounds and right-hand side against the original post. The remaining source-search and independent mathematical/Lean review results come from the preserved worker receipts. I did not repeat the literature search or kernel run. The JSON and PR body disclose the completed proof. [MathOverflow source](https://mathoverflow.net/questions/474969/inequality-involving-factorials)

The unchanged canonical validator passed against the four previously pinned catalogue files. I independently reran its author-specific check for `tharunekam`. The snapshot contained 62,802 known IDs and 62,362 normalized titles. The exact ID and normalized title were absent. Publication must still validate its freshly fetched base. The owner's committed receipt records the fork branch at proposal commit `2ea73a535e788be127010bbda053f92f0182dd10` with parent `37eb90517bc40d91aab4112d53f71fa90b2eed4e`. The coordinator reported no matching PR at 23:50 UTC. The review used those observations and did not make an independent live ref request.

The official proposal procedure calls for one JSON and a normal PR titled `Problem proposal: <title>`. The prescribed title is `Problem proposal: A binomially weighted product inequality for factorial ratios`. Admission requires a valid proposal, three eligible independent approvals of its current revision, no qualifying objection, at least 48 hours open, and no maintainer hold. Reviewers assess whether the problem is genuinely open and suitable as research mathematics. They may consider the disclosed completed proof when assessing it. A merged proposal is followed by separate human statement review and proof checking. [Left to Solve proposal rules](https://lefttosolve.com/propose)

## Owner application and verification

Apply the patch only to the math-work publisher packet. It contains the implementation, recovery tests, README and integrity receipts. The submission fork receives only the proposal JSON through the normal publisher.

From a clean math-work checkout controlled by the current publication owner, set `patch_file` to the absolute path of the delivered patch. The example uses the review workspace path.

~~~bash
packet=research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proposal-cli-ready
patch_file=/workspace/scratch/5e79e4361529/investigation/w03-20261203/resume-2335/cli-review/publisher-recovery.patch
(
  set -eu
  test "$(git rev-parse "HEAD:$packet")" = 45470b0e603d6ceb750cefd89e99e370e1b37a48
  test "$(sha256sum "$patch_file" | cut -d' ' -f1)" = d1418fb127f2af8efaf7da0522ef1fb730448119a95a609b873dab10f84d708a
  (cd "$packet" && sha256sum -c SHA256SUMS)
  git apply --check --whitespace=error "$patch_file"
  git apply --whitespace=error "$patch_file"
  cd "$packet"
  sha256sum -c SHA256SUMS
  python -B -m unittest discover -v
)
~~~

If the packet tree differs, compare the revisions before applying. The supplied `patched/` directory also contains the complete byte-verified publisher bundle. The owner can use `bash ./publish-proposal.sh --reconcile-pr` for an uncertain earlier PR create, `bash ./publish-proposal.sh` for read-only remote preparation, and `bash ./publish-proposal.sh --publish` for the owner-coordinated live publication.

The pristine checkout application, byte-for-byte output comparison, all nine output manifest entries, mutually exclusive CLI options, shell syntax and post-application test run are recorded in `patch-application.json`. Independent original failures appear in `baseline-reproductions.json` and the patched tests in `test-results.txt`. The tests exercised real local Git over the file transport and modeled GitHub responses. They establish deterministic command behavior and recovery decisions under those inputs, while live GitHub availability and reviewer decisions remain unverified.
