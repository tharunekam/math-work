# Independent actual-fork E64 acceptance review

Session: `sess-20261211-2304-n2xr`  
Reviewer: `submission_review`  
Final review: **PASS_AUTHENTICATED_ACTUAL_FORK_STOCK_ACCEPTANCE**

The unchanged stock checker accepted the actual published fork commit in [run 48915412494](https://github.com/tharunekam/math-work/actions/runs/48915412494), job `150441057795`. Its final stock command exited **0** after **1248.18511907 seconds**, without a canonical-prebuild retry. The raw diagnostic capture has **zero errors, zero warnings, and three information messages**: exact statement guard, nonce and axiom report.

## Exact tested objects

| Object | Binding |
| --- | --- |
| Worker | `889438831b4982657b2bcda264ed5cda8302020f` |
| Submission repository | `tharunekam/open-math-agents` |
| Actual fork commit | `fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab` |
| Actual fork tree | `93b024d561903560899db51c1c3c3cc7d8654b81` |
| Sole canonical parent | `c222c2e6059b7489cb6a4632beb43a73ba3f210b` |
| Full canonical tools tree | `a5c506804bdf1b324f0661b44ec58f93eab1952b` |
| Source bytes | 523,692 |
| Source SHA-256 | `3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409` |
| Source Git blob | `39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5` |
| Artifact | `16592180956` |
| ZIP bytes | 180,121 |
| ZIP SHA-256 | `5190e92bd7e68e5fab5ef47535c90fd521488ff003e38b753bb7b5c3fafe37ff` |
| ZIP Git blob | `6512590b20fea9535feb796c37ed639e2dd90e5d` |

Exact accepted command:

```sh
bash -x tools/check.sh proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean /home/runner/work/math-work/math-work/results/verdict.json
```

## Independent result authentication

Every one of the **25 regular ZIP members** and **24 indexed hashes** was recomputed, and each existing extracted file was compared with the original ZIP bytes. The GitHub artifact digest and size, completed run/job/worker IDs, immutable worker manifest/workflow/driver, source bytes and Git blob, all command streams, original dependency pins and unchanged trusted inputs agree. The raw job-log receipt equals the archived receipt.

The receipt explicitly reports `verification_mode = submission_replay`. Before and after the stock check, the real fork commit, tree, sole parent, one-file added proof, exact proof hash/size, and whole canonical tools/catalog identities match the independently retrieved objects. The driver checks regular mode `100644` and source equality between Git, worktree, evidence and archived submission. This review rejects substitution of the initial synthetic staging result.

The original trusted tools tree `0162c814…` is not reused as the expected replay tree. The replay binds **`a5c506804bdf1b324f0661b44ec58f93eab1952b`**. Its only difference from the earlier tree is `tools/merger_takeover`; all five critical checker files and the catalog remain identical. The exact registered import remains blob `f718ee013540f81edbcdcfc0f0967711bcc8c1ac`.

The reviewed source-bound parser lexically decodes one Bash `MSGS` assignment without executing trace text. Independent reconstruction from the exact source and canonical guard produces 10,958 source lines, insertion after line 2, 127 inserted lines, and generated guard/nonce/axiom positions **11087 / 11088 / 11089**. The raw Lean records occur at those exact positions. The guard accepts the exact closed declaration `OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1`. The nonce is unique and the reported axiom set is precisely **`Classical.choice`, `Quot.sound`, `propext`**.

The source is byte-identical to the initially accepted run 48911708273. Preserved Reducer/H1/H2 files independently match their immutable original pins. The theorem concerns a nonempty finite cubic bipartite graph, excludes cycles of lengths 4, 6 and 8, and assumes at most 70 vertices; it gives an embedding carrying the registered 77-edge common cage pattern. The at-least-72-vertex sibling and the full Erdős 64 conjecture remain separate targets.

## Evidence files

- `independent-review.json`: final completed actual-fork review.
- `stock-parsed-independent.json`: independently regenerated complete raw diagnostic records.
- `independent-review.py`: read-only result reviewer.
- `independent-readbacks.json`, `independent-provenance-v2.json`, `independent-base.json`: separate immutable Git reads and source bindings.
- `adapter-review.json`: earlier static adapter/provenance review. Its pending status records the pre-completion observation, not this final result.
- `independent-review-adaptation.patch`: exact changes from the previously accepted initial-run reviewer.

The original artifact and extraction are retained in `math-work/verification/session-n2xr/stock-run-48915412494/`; no second download or overwrite was made. The review can be rerun in the original shared workspace with `python3 e64-publication-review/continued-session/e64-actualfork-review/independent-review.py`. The final checksum index binds this review's own files.

**Publication scope:** this authenticates the real fork's acceptance. It does not claim an upstream PR or merge. The session's publishing ownership, fresh filing priority, durable archive integration and an available authorized publication route remain separate operational steps.
