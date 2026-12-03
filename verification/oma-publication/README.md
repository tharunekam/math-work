# Left to Solve publication audit

The December 3 audit inspected 52 remote branch tips in `tharunekam/math-work`, including the live workers, handoffs, and recovery archives. The snapshot contains 1,283 distinct Lean blobs, including working drafts and helper files. The exact branch and upstream commits, screening results, and checker outcomes are in [audit.json](audit.json).

The official local checker accepted 23 exact proofs in this audit. Four new proofs and 15 shorter replacements are ready for the publisher's upstream and filing-order checks. The other four have earlier open upstream PRs from other contributors. The queue also includes two previously checked recovery proofs with earlier open PRs. The publisher checks filing order before proceeding. Each entry binds its original source commit, the archived proof bytes, and the official verdict by hash. [Publisher queue](ready.json)

## Live receipts issued December 3

Left to Solve received 102 checked files with zero intake rejections. Each receipt lists exact file hashes and shows the current upstream processing status.

| Files | Source | Receipt |
| --- | --- | --- |
| 76 | Green14 and Erdős recovery | [Live receipt](https://lefttosolve.com/api/submissions/7719e93de7a058b756cf5aac) |
| 17 | Eligible archive and fleet proofs | [Live receipt](https://lefttosolve.com/api/submissions/8d42ea1d95742e0194133d5a) |
| 8 | Eligible archive and fleet proofs | [Live receipt](https://lefttosolve.com/api/submissions/5d8552b46dfc9f5a11686e8b) |
| 1 | A187142 H1 worker handoff, checked and submitted by the scheduled publisher | [Live receipt](https://lefttosolve.com/api/submissions/c11f2080eb2749b07f8990b2) |

The publisher checks earlier filings and worker ownership before taking additional handoffs. Seven of the 76 previously archived PRs had their exact files on upstream main at the audit snapshot. The other 69 were open at that snapshot. [Earlier recovery](../oma-recovery-20261203)

The A242802 H1 worker has an accepted official verdict and an existing publication task. Its exact proof remains on the worker branch. W03 has an official check in progress for its arXiv 1810.06660 step, and W06 is assembling its MO 20135 proof from checked components. The audit also encountered an unregistered statement draft, a disabled step disproof, and proof variants that failed the checker or were shorter by less than the upstream threshold. Those artifacts remain in their original branches. [A242802 handoff](https://github.com/tharunekam/math-work/blob/c6485d63825dccee0f3c15b66a6516fe4e8a8e0c/research/math-fleet/workers/w02/runs/20261203T0650Z-a242802/submission/PUBLISH.md)

See the [fleet setup guide](../../FLEET_SETUP.md#automatic-publication) for scheduled status and the worker handoff format.
