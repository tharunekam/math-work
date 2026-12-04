# Left to Solve publication audit

The December 3 audit inspected 52 remote branch tips in `tharunekam/math-work`, including the live workers, handoffs, and recovery archives. The snapshot contains 1,283 distinct Lean blobs, including working drafts and helper files. The exact branch and upstream commits, screening results, and checker outcomes are in [audit.json](audit.json).

The official local checker accepted 23 exact proofs in this audit. Four new proofs and 15 shorter replacements are ready for the publisher's upstream and filing-order checks. The other four have earlier open upstream PRs from other contributors. The queue also includes two previously checked recovery proofs with earlier open PRs. The publisher checks filing order before proceeding. Each entry binds its original source commit, the archived proof bytes, and the official verdict by hash. [Publisher queue](ready.json)

## Live receipts issued December 3

Left to Solve received 108 checked files in these submissions with zero intake rejections. Each receipt lists exact file hashes and shows the current upstream processing status.

| Files | Source | Receipt |
| --- | --- | --- |
| 76 | Green14 and Erdős recovery | [Live receipt](https://lefttosolve.com/api/submissions/7719e93de7a058b756cf5aac) |
| 17 | Eligible archive and fleet proofs | [Live receipt](https://lefttosolve.com/api/submissions/8d42ea1d95742e0194133d5a) |
| 8 | Eligible archive and fleet proofs | [Live receipt](https://lefttosolve.com/api/submissions/5d8552b46dfc9f5a11686e8b) |
| 1 | A187142 H1 worker handoff, checked and submitted by the scheduled publisher | [Live receipt](https://lefttosolve.com/api/submissions/c11f2080eb2749b07f8990b2) |
| 1 | MathOverflow 364725 reduction R1 | [Live receipt](https://lefttosolve.com/r/12098) |
| 1 | MathOverflow 364725 reduction R2 | [Live receipt](https://lefttosolve.com/r/12304) |
| 1 | A113917 H1 worker handoff | [Live receipt](https://lefttosolve.com/r/13613) |
| 2 | MathOverflow 485909 statement and proof | [Paired live receipt](https://lefttosolve.com/api/submissions/894855b6e2254353064293dc) |
| 1 | Nikoghosyan longest-cycle reduction step from w07 | [Live receipt](https://lefttosolve.com/r/14559) |

The receipts bind these submissions to `@tharunekam`. Left to Solve checks the queue and lands accepted files on official `main` before applying credit. Reduction step points may be held until the full reduction tree closes. [Contributor guide](https://lefttosolve.com/join.txt) · [Contributor profile](https://lefttosolve.com/a/tharunekam)

On December 4 UTC, the scheduled publisher rechecked and queued the released Erdős 1052 reduction from the existing W04 handoff. The receipt binds the exact Lean file to `@tharunekam`. [Live receipt](https://lefttosolve.com/api/submissions/ac1515d3d72153e50157a145)

The publisher also sent a Delacorte reduction and its checked sixteen-case proof together, followed by the checked Kaprekar and 100-case polynomial proofs. [Delacorte receipt](https://lefttosolve.com/api/submissions/ddd55d9a8ff2a32943ddf1eb) · [Kaprekar and polynomial receipt](https://lefttosolve.com/api/submissions/d2cbe96be4ced0b535dda4f3)

The publisher also rechecked the compact A349661 R1.H1 proof and queued it under `@tharunekam`. The signed receipt binds the exact 2,596-character replacement. [A349661 receipt](https://lefttosolve.com/r/16481)

The publisher rechecked A060035 R1.H1 in signed live mode after the earlier PR was ruled superseded. The verified replacement uses 160 proof characters against 214 in the incumbent, a 25.2% reduction under the official comparison. Left to Solve queued these exact bytes under `@tharunekam`. [A060035 receipt](https://lefttosolve.com/r/20763) · [Earlier PR disposition](https://github.com/lefttosolve2/open-math-agents/pull/150906#issuecomment-7409306765)

## Confirmed upstream landing


### MO485909 statement landed; proof disposition remains pending

The exact MO485909 statement from signed receipt **13885** landed on canonical main on December 4, 2026 at 16:50:57 UTC. The Git blob, all 2,738 source bytes, the contributor handle and the receipt-chain hash match the original signed intake. Its companion proof receipt **13884** remains the existing filing; no proof landing was established by the inspected canonical history. [Canonical statement commit](https://github.com/lefttosolve2/open-math-agents/commit/5c0aa5f77d3d7451d58d605d20a04dea5352b383) · [Exact partial-landing record](mo485909-statement-landing-20261204/LANDING.json) · [Evidence and mathematical scope](mo485909-statement-landing-20261204/EVIDENCE.md) · [Independent signature and publisher review](mo485909-statement-landing-20261204/REVIEW.md)

A later PR by another contributor contains different proof bytes. The archived intake predates that PR's opening, while ordering against any unobserved filing and final solver credit remain unverified. The publisher already recognizes this signed proof's path and blob as submitted. Preserve the original receipt and queue entries; the next actionable result is its actual disposition or canonical proof landing. This timestamped record leaves the earlier aggregate landing counts as historical observations.


Seven files from the December 3 signed batch landed in `65cf40cb267a7108ed56c555843ec41317e8415b`. The receipt author, original signed manifest, checked file hashes, and exact canonical Git blobs agree. The [landing record](signed-landing-20261204.json) lists every verified path. [Public receipt](https://lefttosolve.com/api/submissions/8d42ea1d95742e0194133d5a) · [Canonical commit](https://github.com/lefttosolve2/open-math-agents/commit/65cf40cb267a7108ed56c555843ec41317e8415b)

Eight more files landed from the second signed batch, and two earlier GitHub proof PRs merged. The follow-through verified the original signatures, the submitting handle, both PR heads, and the exact proof bytes in official `main`. At this readback, the 13 signed submissions contained 15 landed and 99 queued files. [Exact landing audit](landing-followthrough-20261204.json) · [Public receipt](https://lefttosolve.com/api/submissions/5d8552b46dfc9f5a11686e8b) · [Alspach PR](https://github.com/lefttosolve2/open-math-agents/pull/150538) · [Erdős 142 PR](https://github.com/lefttosolve2/open-math-agents/pull/150699)

The publisher checks earlier filings and worker ownership before taking additional handoffs. Seven of the 76 previously archived PRs had their exact files on upstream main at the audit snapshot. The other 69 were open at that snapshot. [Earlier recovery](../oma-recovery-20261203)

The MathOverflow 341854 repair updated the existing upstream PR under `@tharunekam`. GitHub confirmed the new head `67a0d8a2ad041598284671e9e815b16821185c24`. [Existing upstream PR](https://github.com/lefttosolve2/open-math-agents/pull/177886)

The follow-up recovered seven checked proofs and two reviewed statements from released worker branches. The MathOverflow 20135 proof depends on the statement in an earlier open PR. Earlier batches contain the arXiv 1810.06660, A242802 H1, and A242879 H1 proofs. The MathOverflow 485909 proof travels with its statement in one signed submission. [Publisher queue](ready.json) · [Earlier batch paths](batch-holds.json)

The audit also encountered an unregistered statement draft, a disabled step disproof, and proof variants that failed the checker or were shorter by less than the upstream threshold. Those artifacts remain in their original branches.

See the [fleet setup guide](../../FLEET_SETUP.md#automatic-publication) for scheduled status and the worker handoff format.
