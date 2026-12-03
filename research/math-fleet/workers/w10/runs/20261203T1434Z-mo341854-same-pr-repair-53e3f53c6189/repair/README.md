# Current-baseline local repair for MO341854

This is a verified local handoff for [existing PR #177886](https://github.com/lefttosolve2/open-math-agents/pull/177886). The candidate preserves the exact accepted proof and can update the existing submission branch with a normal fast-forward push. It has not been published by the preparer.

## Candidate

| Field | Value |
| --- | --- |
| Candidate commit | `67a0d8a2ad041598284671e9e815b16821185c24` |
| Candidate tree | `79d898e6d3ca8a5d1d4e3da3ee4dc84e0f072c6e` |
| First parent, existing PR head | `e1a6d5dcfebf0ca3236caa9649b06868de695b85` |
| Second parent, refreshed canonical main | `ca8ffb91523457bf086e0bbfc818b420de865548` |
| Actual merge-base with refreshed canonical | `ca8ffb91523457bf086e0bbfc818b420de865548` |
| Actual three-dot diff | `A proofs/mo-341854.lean`, 901 additions and zero deletions |
| Proof Git blob | `27be221169753ea9af86f3c5033851d19e3ec38a` |
| Proof SHA-256 | `dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c` |
| Proof size | 41,359 bytes |
| Bundle size | 954 bytes |
| Bundle SHA-256 | `ebd1e092945ac04dc55a3b7e2640db01a64c7931e0810e8e3e74c75c03f6d04b` |

The tree is exactly the refreshed canonical tree plus the one proof. The old source head is an ancestor. Existing local refs were preserved. The proof and both parent commits were already present, and construction made no network request or remote mutation.

**Independent local review passed** at 14:42:00 UTC. `independent-review.json` binds the exact tree, ordered parents, accepted proof bytes, all 13 checker inputs, and portable bundle. Its SHA-256 is `1b9e1882d058cd3aa6c8b66410e8a637a79882d5b2146aa60f4fd399a60a9120`. The reviewer separately confirmed the actual merge-base, sole proof diff, old-head ancestry, base64 identity, bundle prerequisites, pack checksum, and successful `git bundle verify`. `independent-review-commands.json` preserves that verification.

`merge-repair.json` and `commands.json` contain exact command results and hashes. The original default `write-tree` attempt correctly refused to fetch a missing unrelated canonical blob because lazy fetching was disabled. The successful construction used Git's documented `write-tree --missing-ok` to preserve unchanged canonical blob references in this partial clone. The added proof blob was present and independently hashed. The first failure is preserved in `write-tree-default-failure.json`; no dependency or missing canonical blob was downloaded or copied.

## Official checker applicability

The [unchanged proof](https://github.com/tharunekam/math-work/blob/16f48f7d02d799e5dc9f97bf61acd8f6492cc71a/research/math-fleet/workers/w10/runs/20261203T1358Z-publication-followthrough-53e3f53c6189/proofs/mo-341854.lean) was accepted by the unmodified official checker at revision `758745870260c8ad771ed6e84ecd581d6f545290`, exit 0, on 2026-12-03 at 14:11:55 UTC. The [raw verdict](https://github.com/tharunekam/math-work/blob/16f48f7d02d799e5dc9f97bf61acd8f6492cc71a/research/math-fleet/workers/w10/runs/20261203T1358Z-publication-followthrough-53e3f53c6189/verdict.json) records only `propext`, `Classical.choice`, and `Quot.sound`. The [receipt](https://github.com/tharunekam/math-work/blob/16f48f7d02d799e5dc9f97bf61acd8f6492cc71a/research/math-fleet/workers/w10/runs/20261203T1358Z-publication-followthrough-53e3f53c6189/receipt.json) and [independent replay review](https://github.com/tharunekam/math-work/blob/16f48f7d02d799e5dc9f97bf61acd8f6492cc71a/research/math-fleet/workers/w10/runs/20261203T1358Z-publication-followthrough-53e3f53c6189/independent-replay-review.json) are retained unchanged.

`current-input-equivalence.json` records the fresh checker agent's comparison against canonical `ca8ffb91523457bf086e0bbfc818b420de865548` at 14:34:59 UTC. All **13 consumed checker, catalog, and statement inputs are byte-identical**, with the same pinned Lean/formal-conjectures/Mathlib runtime metadata. Candidate construction also checked all 13 current Git blob IDs against that record. The official replay revision remains `758745...`; input equivalence is the evidence applying its accepted result to the refreshed canonical baseline. No new Lean run or upstream acceptance is claimed here.

## Portable bundle

`w10-existing-pr-merge-repair.bundle` was verified locally. It requires both exact parent commits in the receiving repository and contains only the candidate and small tree changes. `bundle-base64.json` carries the identical bundle as base64, plus its SHA-256 and size, for text-only transport. A decoder can reconstruct and verify it as follows from this directory:

```sh
python - <<'PY'
from pathlib import Path
import base64, hashlib, json
packet = json.loads(Path('bundle-base64.json').read_text())
data = base64.b64decode(packet['data'], validate=True)
assert len(data) == packet['byte_length']
assert hashlib.sha256(data).hexdigest() == packet['sha256']
assert packet['filename'] == 'w10-existing-pr-merge-repair.bundle'
Path(packet['filename']).write_bytes(data)
PY
```

In a repository containing the two parent prerequisites, verify and import the candidate into a new local ref:

```sh
git bundle verify /absolute/path/to/w10-existing-pr-merge-repair.bundle
git fetch /absolute/path/to/w10-existing-pr-merge-repair.bundle refs/heads/local/w10-merge-repair-ca8ffb91-20261203:refs/heads/local/w10-existing-pr-repair
git merge-base ca8ffb91523457bf086e0bbfc818b420de865548 67a0d8a2ad041598284671e9e815b16821185c24
git merge-base --is-ancestor e1a6d5dcfebf0ca3236caa9649b06868de695b85 67a0d8a2ad041598284671e9e815b16821185c24
git diff --name-status --no-renames ca8ffb91523457bf086e0bbfc818b420de865548...67a0d8a2ad041598284671e9e815b16821185c24
```

The expected merge-base is the current captured canonical hash, the ancestor check succeeds, and the diff contains exactly the single proof addition.

## Existing-PR publication handoff

The intended destination remains `tharunekam/open-math-agents`, branch `math-fleet/proof/275041bfaad23f49df9a611e229e74bb1bcd4efc82c6d59343705125acf8e25b`. The authorized agent applying this handoff must acquire current worker/target fences, verify that the live source head still equals `e1a6d5dcfebf0ca3236caa9649b06868de695b85`, and reconcile any subsequent canonical or source changes. If that expected head still matches, this candidate can be pushed normally to the existing branch; no force push or duplicate PR is needed. A changed source head must not be overwritten.

The parent task records the separate blocked remote publication attempt and final lease disposition. This local package makes no claim about remote credentials, current lease ownership, branch updates, or GitHub acceptance. The preparer changed no remote repository, PR, CONTROL record, or lease.

Git documentation: [`commit-tree`](https://git-scm.com/docs/git-commit-tree), [`write-tree`](https://git-scm.com/docs/git-write-tree), and [`bundle`](https://git-scm.com/docs/git-bundle).
