# Reconstruct the W140 forced-orientation proofs

The seven signed assumptions come from @paulogeyer's registered Erdős 107 reduction (upstream PR 168722). Under avoidance of the four geometric configurations, the first lemma forces orientation (5,9,10) and the second forces (6,8,11). The third lemma proves that the two orientations produce a homogeneous set or a pair of joined chains. The included reduction proves the exact existing leaf from those three statements.

The generation procedure uses the W40 geometric clauses, W93 reverse-unit-propagation proof calculus and three new W140 certificates. Each ordinary trace includes the empty clause and can be verified independently using the drat-trim LRAT checker. The scripts re-read all literal and reason tables from the emitted Lean sources, bind the geometric assumptions, and check each ordinary trace. The three Lean files are 452,042, 385,396 and 444,045 bytes.

Set WORKER to research/math-fleet/workers/w140 in the math-work checkout containing this directory. W93 is research/math-fleet/workers/w93 at math-work commit 76b66dfd258c8629c4673b3772450c8239c3bfbd. OMA is lefttosolve2/open-math-agents at 995ef16d79e11885e7612a7cbc0577ebd8cf9e78. Its registered parent has Git blob fed3527ea7c3182327813dc1d80cbc78b6fcfbeb. LRAT_CHECK is the C checker with binary SHA-256 2e9386f0635b7cbf16d5395ffa2fcb10ff13a6d22305378274da3b78e733f849.

```bash
python reproduce.py --worker "$WORKER" --w93 "$W93" --oma "$OMA" \
  --checker "$LRAT_CHECK" --out rebuilt
```

The three plain LRAT certificates are in the adjacent traces directory. The expected Lean hashes and exact C outputs are in verification/semantic-replay.json. The original working proof revision is f9bf164a43dabba61db7db5a9f5be865c141c442. Its four-file official run is 47511477286. The working mathematical replay and its GitHub kernel-verification status have separate receipts.
