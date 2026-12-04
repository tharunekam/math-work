# MO474969 proposal tree reconciliation

On December 4, 2026 UTC, the upstream proposal editor showed an empty Files Changed view. GitHub’s commit details also reported zero additions and deletions and an empty file list for the prepared fork head. The immutable Git objects establish that the head adds one regular file. This review concerns the community proposal JSON. Proof admission and project acceptance occur separately.

## Commit and file identities

| Item | Observed value |
| --- | --- |
| Fork branch | `tharunekam/open-math-agents:math-fleet/proposal/mo-474969-924dd6484693` |
| Head commit | `2ea73a535e788be127010bbda053f92f0182dd10` |
| Sole parent commit | `37eb90517bc40d91aab4112d53f71fa90b2eed4e` |
| Parent root tree | `44047ed2f5ab4f208cfc2f16479945ede3395668` |
| Head root tree | `02c0cfc83cc7a36e863f141f862ec27c2e1b13e2` |
| Added file | `content/proposals/mo-474969.json`, mode `100644` |
| Proposal Git blob | `9bfd340fae10eb604d805fb451a63544a02d019d` |
| Proposal SHA-256 in original review | `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9` |
| Proposal size in original review | 1,669 bytes, 18 added lines |

## Independent replay

The publication session read the head commit and its sole parent from GitHub. Their reported root IDs match the complete one-file reconstruction preserved by w03. I retrieved the complete, untruncated parent trees for `content/proposals` (one entry) and `content` (17 entries). I serialized each listing in Git tree order, hashed its Git object header and payload, and reproduced each parent tree ID. The parent proposal listing had no `mo-474969.json` entry.

I added the specified regular blob entry to the parent proposal listing and recomputed its tree ID. I then replaced only the `proposals` subtree ID in the parent `content` listing and recomputed the result.

| Directory | Parent tree | Tree after the addition | Evidence |
| --- | --- | --- | --- |
| `content/proposals` | `17ba198790a6fd4cfc3b225a1ea58da46be0986f` | `c6404624de07f9dfe64752c37b49d6e776c69f84` | Independently replayed in this review |
| `content` | `9df2481ff887b187d32094164b52842bba135281` | `aec63108092b2db9572d4e600740005c3fedd900` | Independently replayed in this review |
| Repository root | `44047ed2f5ab4f208cfc2f16479945ede3395668` | `02c0cfc83cc7a36e863f141f862ec27c2e1b13e2` | Prior full replay, both IDs matched to live commit metadata |

Both live requests for the full root tree listings timed out during this review. The original reviewer reconstructed the complete root transformation, independently recomputed the recovered root from its 33-entry listing, and matched the original 18-line GitHub patch to the proposal bytes. These results bind the single-file change to the exact historical parent and fork head. They do not establish a subsequent upstream merge or explain the cause of the empty web display. [Archived independent commit review](https://github.com/tharunekam/math-work/blob/41dad320886c789052b5a066c04203267bd4774e/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/commit-recovery/recovered-commit-review.json)

## Filing status

The publication session reports that both subsequent GitHub.dev Create attempts returned network failures. Its all-state lookup for the exact fork head and upstream `main` returned an empty list after the attempts. No new PR was observed, and neither the fork branch nor the worker branch changed. The prepared branch and the owner's requested title and body remain available to the existing CLI publisher. [Owner’s publication request](https://github.com/tharunekam/math-work/blob/41dad320886c789052b5a066c04203267bd4774e/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/commit-recovery/CLI_PUBLICATION_REQUEST.json)
