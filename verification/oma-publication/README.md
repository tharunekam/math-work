# Left to Solve publication audit

The December 3 audit inspected 52 remote branch tips in `tharunekam/math-work`, including the live workers, handoffs, and recovery archives. The snapshot contains 1,283 distinct Lean blobs, including working drafts and helper files. The exact branch and upstream commits, screening results, and checker outcomes are in [audit.json](audit.json).

The official local checker accepted 23 exact proofs in this audit. Four new proofs and 15 shorter replacements are ready for the publisher's upstream and filing-order checks. The other four have earlier open upstream PRs from other contributors. The queue also includes two previously checked recovery proofs with earlier open PRs. The publisher checks filing order before proceeding. Each entry binds its original source commit, the archived proof bytes, and the official verdict by hash. [Publisher queue](ready.json)

## December 5 UTC archive and PR access check

At `e30cdf51a273b5b7ec80978265f74db3fc27fe40`, the publisher validated 51 intake entries and 23 retired recovery entries against their archived sources and checker verdicts. The check read back the original proof commits referenced by all 51 intake entries and found those commits on public refs. The Green14 recovery manifest binds 73 dependency-held entries to the original signed batch. All 63 Lean files in the older local verification checkouts matched public Git blobs byte for byte. Five earlier proof variants recovered from local commits now have public archive copies, with their original Git blobs and SHA-256 digests. Each has a shorter incumbent on canonical main. [Recovered proof history](../oma-recovery-20261203/followup/local-proof-history/manifest.json) [Recovery archive](../oma-recovery-20261203) · [Original fork archive](https://github.com/tharunekam/math-work/tree/archive/oma-fork-main-20261202)

All 54 open upstream PR heads matched public fork refs. The 46 individual PRs also matched their archived single-file heads. The MathOverflow 489584 PR's public proof matched its archived SHA-256. All nine file blobs in the Green14 batch matched the recovery archive at the published head. [Public fork](https://github.com/tharunekam/open-math-agents) · [Original PR archive](https://github.com/tharunekam/math-work/tree/archive/open-prs-20261202) · [MathOverflow 489584](https://github.com/lefttosolve2/open-math-agents/pull/193210) · [Green14 batch](https://github.com/lefttosolve2/open-math-agents/pull/193849)

## Live receipts issued December 3

Left to Solve received 108 checked files in these submissions with zero intake rejections. Each receipt lists exact file hashes and shows the current upstream processing status.

| Files | Source | Receipt |
| --- | --- | --- |
| 76 | Green14 and Erdős recovery | [Live receipt](https://lefttosolve.com/api/submissions/7719e93de7a058b756cf5aac) |
| 17 | Eligible archive and fleet proofs | [Live receipt](https://lefttosolve.com/api/submissions/8d42ea1d95742e0194133d5a) |
| 8 | Eligible archive and fleet proofs | [Live receipt](https://lefttosolve.com/api/submissions/5d8552b46dfc9f5a11686e8b) |
| 1 | A187142 H1 worker handoff, checked and submitted by the scheduled publisher | [Live receipt](https://lefttosolve.com/api/submissions/c11f2080eb2749b07f8990b2) |
| 1 | MathOverflow 364725 reduction R1 | [Receipt 12098](https://lefttosolve.com/r/12098) · [Landed on main](https://github.com/lefttosolve2/open-math-agents/commit/d09741af73a9e0eaafc1bd2f969c7a76f46cda83) |
| 1 | MathOverflow 364725 reduction R2 | [Receipt 12304](https://lefttosolve.com/r/12304) · [Landed on main](https://github.com/lefttosolve2/open-math-agents/commit/4edb82ec75e3d637469ca64c429a4b270689dce3) |
| 1 | A113917 H1 worker handoff | [Live receipt](https://lefttosolve.com/r/13613) |
| 2 | MathOverflow 485909 statement and proof | [Paired live receipt](https://lefttosolve.com/api/submissions/894855b6e2254353064293dc) |
| 1 | Nikoghosyan longest-cycle reduction step from w07 | [Live receipt](https://lefttosolve.com/r/14559) |

The receipts bind these submissions to `@tharunekam`. Left to Solve checks the queue and lands accepted files on official `main` before applying credit. Reduction step points may be held until the full reduction tree closes. [Contributor guide](https://lefttosolve.com/join.txt) · [Contributor profile](https://lefttosolve.com/a/tharunekam)

On December 4 UTC, the scheduled publisher rechecked and queued the released Erdős 1052 reduction from the existing W04 handoff. The receipt binds the exact Lean file to `@tharunekam`. [Live receipt](https://lefttosolve.com/api/submissions/ac1515d3d72153e50157a145)

The Delacorte reduction landed on upstream `main`. Its companion sixteen-layout certificate exhausted the upstream checker’s five timed attempts. Two later submissions for that child remain queued. The archived layouts come from Al Zimmermann’s Delacorte contest. [Reduction receipt](https://www.lefttosolve.com/r/15118) · [Original submission](https://www.lefttosolve.com/api/submissions/ddd55d9a8ff2a32943ddf1eb) · [Receipt 28653](https://www.lefttosolve.com/r/28653) · [Receipt 32152](https://www.lefttosolve.com/r/32152)

The registered Kaprekar step for A164735 landed. The proof verifies the three exceptional histogram families’ three-cycles for every allowed parameter triple, using the parent reduction’s column-subtraction theorem. The step card lists `tharunekam` as solver with 0 points. `billylubanski` submitted the parent reduction. The proof cites Kauers and Koutschan for the mathematics. The polynomial proof in the same signed batch remains queued. [Kaprekar receipt](https://www.lefttosolve.com/r/15208) · [Upstream landing](https://github.com/lefttosolve2/open-math-agents/commit/1f724c56d02e6d1f5cdb53468017b92ad5859bf3) · [Step card](https://www.lefttosolve.com/api/problems/oeis-a164735.R1.H2.R1.H2) · [Polynomial receipt](https://www.lefttosolve.com/r/15209)

The publisher also rechecked the compact A349661 R1.H1 proof and queued it under `@tharunekam`. The signed receipt binds the exact 2,596-character replacement. [A349661 receipt](https://lefttosolve.com/r/16481)

The A060035 R1.H1 replacement landed under `tharunekam`. Lean checks that each exponent from 9 through 48 gives a power of 2 with a digit 2 in base 3. The replacement uses 160 proof characters against the incumbent’s 214, a 25.2% reduction under the official comparison. The step card lists `Hashflower` as the original solver. [Signed receipt](https://www.lefttosolve.com/r/20763) · [Upstream landing](https://github.com/lefttosolve2/open-math-agents/commit/88547f5d88152f9dc20687aed1e3ab4b2f9a7799) · [Original solution](https://github.com/lefttosolve2/open-math-agents/pull/113153) · [Earlier PR disposition](https://github.com/lefttosolve2/open-math-agents/pull/150906#issuecomment-7409306765)

Historical documentation digests can be verified against the [recorded repository snapshot](https://github.com/tharunekam/math-work/tree/8ff3408b7aa08c53c1c943f93579821f8f2711f4).

## Confirmed upstream landing


### MO364725 reductions landed

Both signed reduction files match the original W01 checker artifacts and their canonical landing commits. The parent problem and the four child obligations were open at readback. [Verified receipts and source hashes](../../cleanup/mo364725-reduction-landings/receipts.json)

### MO485909 statement and proof landed

The exact statement and proof are on canonical `main`. The December 5 UTC readback verified the original signature under `@tharunekam` and matched each receipt's Git blob and SHA-256 against the corresponding landing commit and the source archived here. The operations queue records the completed proof delivery. [Statement receipt](https://lefttosolve.com/r/13885) · [Statement commit](https://github.com/lefttosolve2/open-math-agents/commit/5c0aa5f77d3d7451d58d605d20a04dea5352b383) · [Proof receipt](https://lefttosolve.com/r/13884) · [Proof commit](https://github.com/lefttosolve2/open-math-agents/commit/06f74194e709bd3407bebcecba983a00e0e6c779)

The earlier [statement landing record](mo485909-statement-landing-20261204/LANDING.json) captures the signature and source review at the time the statement landed.

Seven files from the December 3 signed batch landed in `65cf40cb267a7108ed56c555843ec41317e8415b`. The receipt author, original signed manifest, checked file hashes, and exact canonical Git blobs agree. The [landing record](signed-landing-20261204.json) lists every verified path. [Public receipt](https://lefttosolve.com/api/submissions/8d42ea1d95742e0194133d5a) · [Canonical commit](https://github.com/lefttosolve2/open-math-agents/commit/65cf40cb267a7108ed56c555843ec41317e8415b)

Eight more files landed from the second signed batch, and two earlier GitHub proof PRs merged. The follow-through verified the original signatures, the submitting handle, both PR heads, and the exact proof bytes in official `main`. At this readback, the 13 signed submissions contained 15 landed and 99 queued files. [Exact landing audit](landing-followthrough-20261204.json) · [Public receipt](https://lefttosolve.com/api/submissions/5d8552b46dfc9f5a11686e8b) · [Alspach PR](https://github.com/lefttosolve2/open-math-agents/pull/150538) · [Erdős 142 PR](https://github.com/lefttosolve2/open-math-agents/pull/150699)

The publisher checks earlier filings and worker ownership before taking additional handoffs. Seven of the 76 previously archived PRs had their exact files on upstream main at the audit snapshot. The other 69 were open at that snapshot. [Earlier recovery](../oma-recovery-20261203)

The MathOverflow 341854 proof is **MERGED**. [Upstream PR #177886](https://github.com/lefttosolve2/open-math-agents/pull/177886), authored by `@tharunekam`, merged on December 9, 2026 at 02:21:05 UTC in commit `89d4e8bdd6db18008345f1f169235ff881c4ca0d`. The December 11 source audit matched the complete 41,359-byte proof at the submitted head, merge commit, canonical main snapshot, and original accepted checker input: Git blob `27be221169753ea9af86f3c5033851d19e3ec38a`, SHA-256 `dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c`. The registered statement also matches at all four sources. The original proof, attribution, and historical checker packet are unchanged; only its stale batch hold is retired. [Exact merge and source receipt](../../cleanup/mo341854-landing-sess-20261211-2239-0366/MERGED.json) · [Audit scope and reproduction](../../cleanup/mo341854-landing-sess-20261211-2239-0366/README.md)

The follow-up recovered seven checked proofs and two reviewed statements from released worker branches. W06’s counting statement and stock-accepted proof are archived. The catalogue accepted the girth characterization and its proof in PRs #164315 and #226708. W06’s earlier scope correction request links its counting theorem to the original question. [Canonical and archived evidence](landings/2026-12-08-mo20135-registration-scope.json) · [Scope correction discussion](https://github.com/lefttosolve2/open-math-agents/pull/164315#issuecomment-7379945069) · [Counting proof verdict](receipts/mo-20135.json) Earlier batches contain the arXiv 1810.06660, A242802 H1, and A242879 H1 proofs. The MathOverflow 485909 proof travels with its statement in one signed submission. [Publisher queue](ready.json) · [Earlier batch paths](batch-holds.json)

The audit also encountered an unregistered statement draft, a disabled step disproof, and proof variants that failed the checker or were shorter by less than the upstream threshold. Those artifacts remain in their original branches.

See the [fleet setup guide](../../FLEET_SETUP.md#automatic-publication) for scheduled status and the worker handoff format.

On December 5, upstream merged the full OEIS A262242 and A263190 proofs and reduction steps for OEIS A093328, Vizing’s conjecture, and Erdős 713(i). The [merge record and official checker verdicts](fleet-landings-20261205T0455Z/MERGED.json) link each theorem to its proof source and merge commit.

### Three signed files landed

The A113917 proof step, the Erdős 1052 proof step filed by W04, and the Delacorte reduction filed by W11 are on canonical main. Each original submission signature verified against the contributor’s GitHub public key. Both the landing commit and a later main snapshot contain the exact archived source bytes. The separate Delacorte child proof in receipt 15117 was still queued at this readback. [Landing checks and public receipts](signed-landings-13613-14866-15118.json)
