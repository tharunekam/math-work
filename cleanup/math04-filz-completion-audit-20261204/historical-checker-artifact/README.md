# Original checker artifact for the Filz prime-circle proof

The exact proof accepted by the Lean kernel for upstream PR #140472 is the proof that landed on December 3. GitHub returned blob `6a24fe84c34a1e433256e6156f8ed5db9e25ab0b` for `proofs/arxiv-1804.07104.lean` at both the tested temporary merge `b81b605eaea4cb120f454e3af2a89470b1bc5c15` and the canonical merge `3ca42d75aabcfd5f10cc83b1a664b30f1876dbfc`. Hashing the 420,808 source bytes reproduced that Git object ID and SHA-256 `563bd5b208ba1e1a1049d408560148c0f90fe927d6e95e1b5e87584d6ec45b7d`. [Upstream PR](https://github.com/lefttosolve2/open-math-agents/pull/140472) · [Tested source](https://github.com/lefttosolve2/open-math-agents/blob/b81b605eaea4cb120f454e3af2a89470b1bc5c15/proofs/arxiv-1804.07104.lean) · [Merged source](https://github.com/lefttosolve2/open-math-agents/blob/3ca42d75aabcfd5f10cc83b1a664b30f1876dbfc/proofs/arxiv-1804.07104.lean)

The original job artifact records the exact axiom trace for `OMA.solution` as `[propext, Classical.choice, Quot.sound]`. It records an accepted verdict, the target `type_of% @OMA.S_arxiv_1804_07104.main`, the prerequisite statement path, compiler warnings, and an empty checker error list. Job 141665661726 succeeded on November 30. The archive file `pr.txt` identifies PR 140472. [Original checker job](https://github.com/lefttosolve2/open-math-agents/actions/runs/46364101529/job/141665661726) · [Artifact 15352851061](https://github.com/lefttosolve2/open-math-agents/actions/runs/46364101529/artifacts/15352851061)

The earlier evidence review left two questions open. The matching blobs identify the tested source, and the original verdict names each axiom. [Earlier evidence review](../final-evidence-review.md) · [Signed-certificate review](../signed-evidence-review.md) · [Merge receipt](../merge-receipt.json)

`verdict.zip` contains the original downloaded artifact. `verdict.json` contains the original member bytes. `provenance.json` records the observation time, source endpoints, immutable revisions, job steps and hashes. Verify the artifact and the archived proof from the repository root with the following command.

```sh
python3 -I cleanup/math04-filz-completion-audit-20261204/historical-checker-artifact/verify.py --proof cleanup/math04-filz-completion-audit-20261204/proof.lean
```
