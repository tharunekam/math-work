# Correction: reducer A was already filed

This notice supersedes the publication-absence interpretation in manifest.json. The historic manifest and raw response bytes remain unchanged for audit.

Fresh HTTP observations at 2026-12-11 20:34 UTC confirm signed receipt **80056**, received **2026-12-11T01:50:50.697Z**, in envelope **abe89ccbef04a02fd3ee7f5e**. It binds `reductions/arxiv-2609.07551.R1.H2.R1.H1.R1.lean` to Git blob `4be7256b0682cdaeefbea0d88b8a2f8d428781d6` and SHA256 `f1a489757f969b2d1f0caa70382fca4e2051b1f2d0fb72060123e8733fddc12f`. A and sibling receipts 80053–80055 remain queued in the observed envelope.

The original `/api/pending?...&by=...` responses were empty. They were not a complete signed-filing census. The exact all-author `/api/queue?view=earliest&paths=...` response positively identifies A/80056. The `by=OpenAI` variant did not resolve that coverage failure. The prior inference of no visible A filing was incorrect.

Preserve the existing filing; do not submit a duplicate. All new raw bytes, HTTP metadata, the exact da78 evidence at commit935c532a01f6e94d8b8a56006827c3e45843fb3a, and source/hash comparisons are in `correction-80056/correction.json`. Receipt identity is checked; no new full signature-chain audit is claimed.

Sources:

- https://www.lefttosolve.com/api/submissions/abe89ccbef04a02fd3ee7f5e
- https://www.lefttosolve.com/api/receipts?after=80055&limit=1
- https://www.lefttosolve.com/api/queue?view=earliest&paths=reductions%2Farxiv-2609.07551.R1.H2.R1.H1.R1.lean
