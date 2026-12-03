# A242879 finite H1 publication handoff

**The unmodified official checker accepted the finite H1 proof locally.** The run returned exit 0 on detached commit `7a5f9d1422de195477abd7d1c0c5bb8d5dc2c163` in 803.091 seconds. All 105 input files matched before and after. The independent review confirmed the exact statement guard and the three reported axioms, `propext`, `Classical.choice`, and `Quot.sound`. Fleet CONTROL recorded `official_checked` at revision 1163. Upstream submission and merge remain outstanding. [Raw accepted verdict](https://github.com/tharunekam/math-work/blob/6a30bf6bcbb4066e6b5e920d6a6847323c5c7556/research/math-fleet/workers/w04/runs/20261203T102950Z-a242879-recovery/verdict.json) · [Independent terminal review](https://github.com/tharunekam/math-work/blob/6a30bf6bcbb4066e6b5e920d6a6847323c5c7556/research/math-fleet/workers/w04/runs/20261203T102950Z-a242879-recovery/evidence/a242879-split15-independent-terminal-review.json) · [Fleet record](https://github.com/tharunekam/math-work/blob/9a90b8053a5053f8b22e399e4c47c2b0593b8af7/research/math-fleet/CONTROL.json)

The argument, 3,001-entry prime table certifying 3,000 adjacent pairs, and table of witnesses for 2,997 cases were originally contributed by **joaonevess**. The author's PR was closed before the required reduction merged. W04 retained those inputs and broke the certificate checks into groups of at most 15 entries. H1 covers `4 ≤ n ≤ 3000`. The case `n > 3000` is the separate H2 step. [Original PR #148823](https://github.com/lefttosolve2/open-math-agents/pull/148823) · [Prerequisite PR #140226](https://github.com/lefttosolve2/open-math-agents/pull/140226) · [Revised proof source](https://github.com/tharunekam/math-work/blob/ca700b620afd94b59a276d8c43f6e4f2a7265a79/research/math-fleet/workers/w04/runs/20261203T102950Z-a242879-recovery/split15-v1/proofs/oeis-a242879.R1.H1.lean)

| Item | Value |
|---|---|
| Candidate head | `7a5f9d1422de195477abd7d1c0c5bb8d5dc2c163` |
| Canonical parent | `39fbfc5d06b11b30d423c117e3f2e6d48a82bce6` |
| Complete candidate tree | `f63a4e08accb2f5d41660777347285e64aa3041a` |
| Added path and mode | `proofs/oeis-a242879.R1.H1.lean`, `100644` |
| Proof size | 129,667 bytes |
| Proof Git blob | `810c6dca911db57dca983fa10250f4454f5f6912` |
| Proof SHA-256 | `b8b9f5f662b4d1d7b26062b6cf62fc02776a04fc02da3ba5e9fea1ca506e7c80` |
| Raw commit size | 553 bytes |
| Raw commit SHA-256 | `8bd71a4b9aeafd55964df31c7f4bde248a515b006add9ec97b9aa8b872baae95` |
| Manual publication branch | `math-fleet/proof/9d6f29e438d0714488b658be9f720f95b53e64aaea590bd57417964c0e91150d` |

[Raw Git commit](https://github.com/tharunekam/math-work/blob/e8c306f31e025c7d65d812e34daa0ed619c31948/research/math-fleet/workers/w04/runs/20261203T102950Z-a242879-recovery/clean-head/commit.raw) · [Initial input hashes](https://github.com/tharunekam/math-work/blob/e8c306f31e025c7d65d812e34daa0ed619c31948/research/math-fleet/workers/w04/runs/20261203T102950Z-a242879-recovery/clean-head/verification/attempt2-split15-inputs-before.json)

## Restore the Git objects locally

Use Python 3 and Git in a SHA-1 clone that already contains the canonical parent and its tree objects. The clone can be a worktree or a bare repository. The two packet inputs are the included proof under `proofs/` and `commit.raw`. The helper disables remote access and lazy fetching.

```sh
python3 restore_checked_commit.py --verify-only /path/to/existing/clone
python3 restore_checked_commit.py /path/to/existing/clone
```

The first command validates the graph in a temporary bare repository. The second imports the verified proof blob, proofs subtree, root tree and exact raw commit into the clone's object database. Before importing anything, the helper checks input lengths and hashes, reconstructs the full tree using a private temporary Git index, verifies the sole parent and checks the recursive one-file delta. It then checks that the destination HEAD, refs, current index, and any working copy of the named proof have been preserved. The caller can repeat an interrupted import. These unreferenced objects can be left for normal Git garbage collection. Restoration performs no checkout, publication, or Lean verification.

The Git restore helper reports only its object checks. The accompanying `verification/` directory contains the exact raw verdict, run metadata, independent review, and both 105-file input snapshots. `manifest.json` binds those files by size and SHA-256.

## Upstream publication

1. Revalidate the canonical target and prerequisites, the checked source digest, all authors’ open batch changed-file lists, filing priority, and any all-state PR matching the exact fork branch or head. Resolve an uncertain external request by readback before retrying. The site lease in the PR body is `none`. W04’s generation-fenced fleet lease is separate.
2. Use the existing `official_checked` record for this exact head. A worker-owned manual batch requires the live worker and target fences and a fresh, committed, read-back `authorize_publish` intent. Reconfirm its expiry before writing. The publisher code reviewed at math-work main commit `c711d2cb557501d7a5b28d8868bd29b5d64d7255` still emits a generic PR body without `Model:`. The checked proof itself acknowledges #148823 on line 3. The prepared manual PR body also supplies the actual Model and describes the source contribution. The manual route keeps publication responsibility with the intent owner and uses no publisher readiness marker. [Coordinator contract](https://github.com/tharunekam/math-work/blob/27156cbf7c00c3f32bab3351685740a5db17d1af/research/math-fleet/tools/coordination.py#L175-L222) · [Publisher body construction](https://github.com/tharunekam/math-work/blob/c711d2cb557501d7a5b28d8868bd29b5d64d7255/tools/oma_publish.py#L421-L445)
3. The authenticated owner can submit a `[batch]` PR with `PR_BODY.md` after reading back the exact fork branch at the checked head. Record `submitted` only against a confirmed upstream PR URL and matching head, digest and file. Preserve the per-file upstream outcome and canonical landing commit before reporting a merge.
