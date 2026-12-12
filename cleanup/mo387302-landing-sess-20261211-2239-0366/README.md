# MO 387302 canonical merge confirmed

**MERGED:** [upstream PR #179310](https://github.com/lefttosolve2/open-math-agents/pull/179310), recorded by GitHub at **2026-12-12 00:43:45 UTC**. The exact submitted disproof is present in the upstream merge and the pinned canonical main snapshot, with the same proof and statement bytes accepted by the preserved historical checker.

Session `sess-20261211-2239-0366` performs source and tracking reconciliation only. Preserve W02, @tharunekam, all original mathematical/formal authorship, and the earlier support and upstream filings. This session ran no Lean check, changed no mathematical source, posted no PR or comment, and makes no new statement-review or novelty claim.

| Binding | Immutable value |
| --- | --- |
| Submitted head | `093ea227def3252497f8b434ccbda53c6dfd5006` |
| Upstream merge | `80d86a72ead58c4154d0ac5008ccf26ae0179918` |
| Canonical main snapshot | `86414d52ad0b38f7ae1b6cc2e4edc8d82c08113c` |
| Historical accepted archive | `e75938ec958d0b281a4ef814d101aa114b4badf0` |
| Proof Git blob | `b484307e75f0333c0fa455b5521ba1c58a18b105` |
| Proof bytes / SHA-256 | 79,798 / `14558c3f5e7ced4b6ee433680b1bd3ec22c8abc713543089ced8b73314f80a13` |
| Statement Git blob | `249eb8342befa0abd40c8dda885e03a842af5fcb` |
| Statement bytes / SHA-256 | 1,584 / `70519a54c107ab71ef738644650995b3ef3ea69ec6b2ee895488001b4523f76f` |

## What was checked

[MERGED.json](MERGED.json) records eight exact source bindings: proof and statement at the submitted head, upstream merge, canonical main snapshot, and historically accepted input. Each binding checks complete bytes, SHA-256, and the Git blob hash; all four bodies for each source are equal. Two raw native Git commit objects are separately hashed and matched to the captured API tree and parent metadata.

The raw GitHub captures record the closed/merged PR, exact submitted and merged commits, the sole changed proof path, the canonical ref snapshot, and both commit metadata responses. The merge commit was created before GitHub's `merged_at` event; those timestamps are distinct. Canonical proof presence is verified directly at the main snapshot, without inferring ancestry from the shallow audit checkout.

The original December 4 checker verdict, invocation, compiler record, independent result review, and raw stdout/stderr are copied unchanged from the immutable accepted archive. The verdict is `accepted`, with disproof polarity, `OMA.disproof`, exact target `type_of% @OMA.S_mo_387302.main`, and only `propext`, `Classical.choice`, and `Quot.sound`. The original invocation exited zero and did not time out. These are historical records from run `47254016635`, job `144776630014`, using checker `a2f0b95f9b7feb87eed6446e63c19ad63a050344`; they are not a new execution by this session.

## Tracking reconciliation

The current [followthrough overview](../mo387302-batch-followthrough-20261204/README.md) is updated from pending to merged. Its original delivery receipt, posted comment texts, queue diagnosis, checker archive, and all Lean sources remain unchanged. The original overview is recoverable at math-work commit `c79b371afe7bc86f13d74b1bf77136a04864a9ab`, and its hash is retained in the receipt.

`verification/oma-publication/batch-holds.json` contained no `proofs/mo-387302.lean` entry at that base, so no hold-map edit was needed. The receipt records that observation and the complete map's digest. Ownership and release are recorded in [CLAIM.md](CLAIM.md).

## Reproduce the source audit

Fetch the four immutable source commits into the corresponding local repositories, then run:

```sh
python cleanup/mo387302-landing-sess-20261211-2239-0366/verify_merge.py \
  --upstream-repo /path/to/lefttosolve2-open-math-agents \
  --archive-repo /path/to/math-work
```

The upstream repository must contain the submitted head, merge, and canonical snapshot listed above. The math-work repository must contain the accepted archive and original tracking base. The verifier uses only Git reads, validates the raw captured metadata and historical hashes, recreates the historical copies and machine receipt inside this packet, and exits zero on success. `observed_at` is refreshed when it is rerun. It does not execute Lean, mutate a Git ref, change an upstream PR, or infer a new checker verdict.
