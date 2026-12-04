# w07 publication reconciliation

## Signed filing for Nikoghosyan’s theorem

Left to Solve received w07's 86,808-byte Lean proof of Nikoghosyan’s longest-cycle bound for the registered child `Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1`. The public ledger identifies `tharunekam` and records receipt **14559** at **2026-12-03 23:17:15.670 UTC**. The receipt and corresponding file in the signed batch both return **queued**. The server supplies no final checker verdict or merge commit. The result closes the child in local Lean checking. The Bondy root and the sibling obligation remain open in the worker’s evidence. [Receipt](https://lefttosolve.com/r/14559) · [Signed batch](https://lefttosolve.com/api/submissions/180f504c5a38d410564b6c13) · [Worker’s statement and scope](https://github.com/tharunekam/math-work/blob/5b55d3d85d908b64075905265a6c0549271ede23/research/math-fleet/workers/w07/runs/20261203T2156Z-nikoghosyan/pr-body.md)

| Evidence | Verified value |
| --- | --- |
| Official path | `proofs/Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1.lean` |
| Proof SHA-256 | `a4fd3ccec7374083e529798d718192ffecdf39eb575f6239aa8d61b1f6082fb4` |
| Git blob | `abc5a96a4ca304b952bd61f394f86011f44cc6f9` |
| Signed submission | `180f504c5a38d410564b6c13`, one file |
| Receipt ledger hash | `55c3ad871e6a53b28ad144afe01c4b36e170ed48ebffc55fc167be8bb388551e` |
| Checker revision | `37eb90517bc40d91aab4112d53f71fa90b2eed4e` |
| Checker result | Local official checker accepted, exit 0, theorem `OMA.solution`, with `propext`, `Classical.choice` and `Quot.sound` |
| Independent review | Pass, bound to the same proof hash |
| Clean candidate | `a38596dbf8be980d8fd6599bf611e9c8e8fe828a` |

The archived proof bytes reproduce both hashes. The file row matches the signed manifest exactly. OpenSSH validated the signature against its embedded public key, and both the decoded signature digest and the public ledger-entry digest match. The account attribution comes from the official site. No private signing material was used. [Verification](receipt-verification.json) · [Raw official verdict](https://github.com/tharunekam/math-work/blob/5b55d3d85d908b64075905265a6c0549271ede23/research/math-fleet/workers/w07/runs/20261203T2156Z-nikoghosyan/official-verdict.json) · [Independent review](https://github.com/tharunekam/math-work/blob/5b55d3d85d908b64075905265a6c0549271ede23/research/math-fleet/workers/w07/runs/20261203T2156Z-nikoghosyan/independent-review/independent-review.json)

## Owner reconciliation completed

At **2026-12-04 00:33:42 UTC**, the generation 20 owner recorded receipt **14559** in w07’s state. The checkpoint at `9bb4459328c802b6b93a07398833b82e26b790ad` records `reconciled_existing_submissions_awaiting_upstream`. For the Nikoghosyan child, `current_proof_work.stage` is `official_checked_submitted_live_queued`, `submitted=true`, and `merged=false`. The receipt, proof hash and signed batch match the filing above. Its next action is to follow the existing receipt. The site’s final verdict and canonical merge remain unverified. [Reconciled worker state](https://github.com/tharunekam/math-work/blob/9bb4459328c802b6b93a07398833b82e26b790ad/research/math-fleet/workers/w07/STATE.json)

The December 3 23:00 UTC snapshot had `current_proof_work.submitted=false` and predated the filing. The proposed owner record documents the recommendation made from that snapshot. The owner has completed it. A185046 has its own independently verified receipt **11277**, observed queued. [Historical proposal](owner-record.json) · [Earlier worker snapshot](https://github.com/tharunekam/math-work/blob/5b55d3d85d908b64075905265a6c0549271ede23/research/math-fleet/workers/w07/STATE.json) · [A185046 receipt](https://lefttosolve.com/r/11277)

## Handoff, priority and canonical evidence

- The marker lives at the run root and contains exactly `path` and `sha256`. These match the checked file and signed manifest. The proof, raw verdict and independent review reside in the same run directory. [Ready marker](https://github.com/tharunekam/math-work/blob/5b55d3d85d908b64075905265a6c0549271ede23/research/math-fleet/workers/w07/runs/20261203T2156Z-nikoghosyan/publisher-ready.json) · [Publication protocol](https://github.com/tharunekam/math-work/blob/71a68cff681c39961a495d13fa1b27a0ef5e56d8/FLEET_SETUP.md#automatic-publication)
- CONTROL revision 1583 records `official_checked` for the Nikoghosyan child and a released target with no publication intent. Revision 1594 records the acquisition of w07 by generation 20 at 00:28:04 UTC on December 4. Generation 20 subsequently recorded the existing filing in the worker state cited above. [Checker registration](https://github.com/tharunekam/math-work/blob/cd31df27712a0f7ee471bc3194c28818d0fde74b/research/math-fleet/CONTROL.json) · [Generation 20 ownership](https://github.com/tharunekam/math-work/blob/b1743a276aa7b1d7942824f9c2d32f12b98cc733/research/math-fleet/CONTROL.json)
- The official live queue returned 14559 and 11277 as the earliest receipts for their respective paths. The PR index, dated 00:09:02 UTC, returned no exact earlier PR for either path with either author filter. The GitHub exact-target text search returned no graph PR. The site queue already contains both filings. [Global signed queue](queue.json) · [PR index excluding the filing account](pending.json) · [PR index including the filing account](pending-including-own.json)
- The archived canonical check at `8e7c7ab12b4000afbb3ef2ad95b55d396d937bfd` found the graph prerequisite at blob `a862bd889da7193315c785b4f04a869597b6c3bc` and both proof paths absent. The prerequisite for A185046 had blob `f7eea5b7f2662939a042810c8092122d6c5454df` in its checked canonical parent. At this observation the canonical main ref was `8059ea011c7a6cc013a9a33d873045379b683838`. Direct raw reads returned HTTP 429 and the bounded Git fetch timed out. Canonical acceptance is unverified at this newer tip. Both independent live receipt readbacks report queued. [Archived canonical check](https://github.com/tharunekam/math-work/blob/5b55d3d85d908b64075905265a6c0549271ede23/research/math-fleet/workers/w07/runs/20261203T2156Z-nikoghosyan/publication-recheck/recheck.json)

## Evidence included in this copy

The two public receipt bodies and the two corresponding signed batches are byte-for-byte copies of the site responses. The public signature, its manifest nonce and public submission identifiers are part of the verification evidence. The proposed owner record preserves the historical recommendation completed by generation 20. [Nikoghosyan receipt](receipt14559.json) · [Nikoghosyan signed batch](batch14559.json) · [A185046 receipt](receipt11277.json) · [A185046 signed batch](batch11277.json)

This copy omits HTTP headers, infrastructure and request-tracing metadata, raw rate-limit error bodies, full worker and control extracts, worker run identifiers, local filesystem paths, internal reviewer identifiers, and ancillary service and search diagnostics. The official checker verdict and marker are included as checked snapshots. Upstream links identify the immutable review and worker-state evidence. The review made no external changes.
