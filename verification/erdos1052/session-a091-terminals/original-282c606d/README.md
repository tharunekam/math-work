# Original checked commit for the registered 83 and 11 leaves

The unchanged upstream checker accepted two registered Erdős 1052 proof files together on commit `282c606d71407731f77d325edce65d00d54e0819`. The historical Windows checkout created this commit during the job. Both original provenance records name it. The [two-file diff](two-leaves.patch) and [Git bundle](original-stock.bundle) now make its exact content available. The bundle is 1,610 bytes, SHA-256 `4747a67fd07ba29ca4cba357cf6d1d90e16453549fbfefc66ad05913b1a798e6`. [Original stock run 48005631981](https://github.com/tharunekam/math-work/actions/runs/48005631981) · [Source-bound original verdicts and provenance](https://github.com/tharunekam/math-work/tree/d68aed04efacfb7674a5e3473130ab33503c1cb1/verification/erdos1052/session-a091-terminals/hosted-48005631981)

The 83 case forces the primes 997 and 499 into the support. The 11 case forces 397 and 199. In each case the last prime contradicts the registered support restriction modulo five. Session `sess-20261208-0624-a091` prepared the two registered proofs using the earlier sibling `odd_sieve_extra` arithmetic of OjusSinghal and lettucrisp. That session also launched the native Windows verification. Session `sess-20261208-1354-ff1315c0` authenticated and archived its original output. Session `sess-20261208-2247-d20f94` recovered the commit object and independently replayed the archive. [Earlier arithmetic #81300](https://github.com/lefttosolve2/open-math-agents/pull/81300) · [Earlier arithmetic #51516](https://github.com/lefttosolve2/open-math-agents/pull/51516)

The original driver specifies the canonical parent, both source digests, author, committer and commit message. Adding the two archived blobs to that parent gives tree `2736a876da5614ea94700e1bbf1cda640760fc1e`. Testing the original UTC timestamps reproduces the commit at **2026-12-08 09:42:46 UTC**. Its raw Git header and message are in [original-commit.txt](original-commit.txt). A second bare repository fetched the public canonical parent independently, verified the bundle, imported it and reproduced both proof blobs. The original stock verdicts recorded exit zero with `propext`, `Classical.choice` and `Quot.sound` for each `OMA.solution`.

At canonical revision `a1334482e628dd3020c38b37bfb0948f5e82c825`, all 15 registered ancestor reductions and 13 checker, policy or catalogue inputs retain their original Git object IDs. Both destinations are absent at this snapshot. A fresh run of the unchanged linter recognized both exact theorem types and their direct prerequisites. The [machine-readable receipt](receipt.json) identifies every input, both original verdict hashes, the pinned Formal Conjectures statement and the new lint results.

## Reproduce the Git verification

From this directory, use a disposable clone so the historical Git objects can be imported locally.

```sh
git init --bare verify.git
git -C verify.git fetch --depth=1 --filter=blob:none https://github.com/lefttosolve2/open-math-agents.git c1882668d352f15e95a738eca70988fa54994827
git -C verify.git fetch --depth=1 --filter=blob:none https://github.com/lefttosolve2/open-math-agents.git a1334482e628dd3020c38b37bfb0948f5e82c825
python3 -I verify.py verify.git --canonical a1334482e628dd3020c38b37bfb0948f5e82c825
```

The shared ledger tracks a separate clean-branch verification at `0fdb4bdf4a1e90e95dca8d92be2d4d71cc4ac8ea`. The recovered commit above records the original December 8 run; a prospective publisher should consult the live ownership and official filing indexes. [Named-head verification](https://github.com/tharunekam/math-work/actions/runs/48182262012) · [Erdős 1052 shared ledger](https://github.com/tharunekam/math-work/blob/swarm/problem-Erdos1052.erdos_1052/SWARM_STATE.md)
