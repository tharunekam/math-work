# Left to Solve publication audit

The December 3 audit inspected 52 remote branch tips in `tharunekam/math-work`, including the live workers, handoffs, and recovery archives. The snapshot contains 1,283 distinct Lean blobs, including working drafts and helper files. The exact branch and upstream commits, screening results, and checker outcomes are in [audit.json](audit.json).

The official local checker accepted the 23 exact proofs in this directory. Four new proofs and 15 shorter replacements are ready for the publisher's upstream and filing-order checks. The other four have earlier open upstream PRs from other contributors. The publisher checks their status before proceeding. Each entry binds its original source commit, the archived proof bytes, and the official verdict by hash. [Publisher queue](ready.json)

The 97 previously recovered submission files are already on two fork batch branches. At the first scheduled reconciliation, both branches had their archived heads, neither had a confirmed upstream PR, and the Left to Solve filing-order lookup returned HTTP 503. The scheduled publisher retains both for retry. The archive of 76 earlier PRs contains seven whose exact files were found upstream during recovery. GitHub still listed 69 of the account's upstream PRs open at this audit. [Earlier recovery](../oma-recovery-20261203)

The A242802 H1 worker has an accepted official verdict and an existing publication task. Its exact proof remains on the worker branch. W03 has an official check in progress for its arXiv 1810.06660 step, and W06 is assembling its MO 20135 proof from checked components. The audit also encountered an unregistered statement draft, a disabled step disproof, and proof variants that failed the checker or were shorter by less than the upstream threshold. Those artifacts remain in their original branches. [A242802 handoff](https://github.com/tharunekam/math-work/blob/c6485d63825dccee0f3c15b66a6516fe4e8a8e0c/research/math-fleet/workers/w02/runs/20261203T0650Z-a242802/submission/PUBLISH.md)

See the [fleet setup guide](../../FLEET_SETUP.md#automatic-publication) for scheduled status and the worker handoff format.
