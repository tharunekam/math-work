# Registered targets and w01 publication reconciliation

**Decision at 01:55 UTC, 4 December 2026.** This bounded search found zero new targets with a verified closeable, source-faithful obligation and a clear publication path. It also found zero dormant w01 proofs to send. The exact three existing signed receipts stay with the publisher. The original mo-364725 remains in research.

## Five superseded historical w01 records

The old registry retained these records at official_checked. The official site names a different author for every accepted exact path. For each row, Git independently showed that the file blob at the listed historical commit equals the blob at the pinned canonical head. These findings concern earlier publications.

| Exact target | Officially credited author | Canonical PR | Historical commit at the pinned blob |
|---|---|---:|---|
| Erdos324.erdos_324.R1.H1 | IgorReszczynski | 76856 | a3a36736865b3820e68825cf447f23019c0a7215 |
| Erdos386.erdos_386.variants.forall.R1.H1 | shakayami | 106143 | 471f927a8bf7fd9630b1883fc358868fd2c17f45 |
| oeis-a108069.R1.H1 | manolosake | 125066 | 5e51b49c505ff61a4cb3cf06a7619119164962a1 |
| oeis-a338686.R1.H1 | circular-reference-101 | 111031 | d126b09a55b82c8f8134dffe07666e727f4bc507 |
| oeis-a350012.R1.H1 | JarethWayneHill | 109929 | c8effae57822c85ab1ecff8e4c495f71e87e0b3a |

Sean McLellan shortened the first proof after PR 76856 merged at a8d4dda669593c674798f01b56f18b6ba5edff4c. The w01 fork blob differs from the pinned canonical version. historical-attribution.json records all five pinned blob IDs, the five w01 SHA-256 values, and each official solution record. Some step APIs also return solved=false alongside a populated solution. The actual proof path, historical commit and attributed official solution settle the five cases.

The legacy w01 owner had 20 entries, including the original. Of the remaining previously checked targets, A187142 was already in the signed queue and A162657 was explicitly held because earlier competitors had already filed. Nine entries were already accepted. The three research entries comprise the known earlier Erdos142 false-step report, the superseded A290342, and the current original. The prime-cyclic helper lacked a registered exact submission target. The operations registry separately contained 85 Left to Solve tasks, with 45 in work, 22 blocked, 18 submitted and zero ready. The eight work-phase tasks historically hashing to w01 were the five superseded records, the Erdos142 record, the helper and the original. Prior work records remain under their existing ownership. Neither the registries nor receipts were changed.

## Scope of search

The five catalog inputs and their byte hashes are in receipt.json. Statement and reduction path data were read from the immutable canonical tree at 38619ed6bf410768129775772cf21258328a7815. The old worker path first applied exact SHA-256 integer modulo 10, five recorded w01 overrides, both registries, and the 16 w01 STATE exclusions. It yielded 26 remaining known original declarations without direct proof paths, 787 registered leaf excerpts from blob-matched local sources, and 19 additional excerpts from a later local source cache. A small further sample used other available recent local reduction sources.

Current ORCHESTRATION also permits new work outside that legacy shard when existing ownership and the intake are respected. The wider check covered the 93 reductions added between the earlier local history pin and the canonical pin, selected exact obligations from that interval, and used a whole-local-corpus numerical and bounded-quantifier screen. The screen returned 106 short syntactic matches, including unbounded propositions with bounds only on inner variables. Both the legacy and signed exact-path services were checked in three batches: 62 recent/check paths, 37 numerical matches, and 70 registry-unclaimed OEIS/MO/MSE known-root paths lacking direct proof entries. The 70 were selected from a saved two-page 339-item site known/unsolved view. These samples overlap. Their service responses and dates are in filings.json. Bespoke checks also covered the exact problem, its source brief, and parent/leaf desks for promising hits. Signed receipts can appear before the legacy pending index or any desk update.

## Decisive exclusions

| Registered target | Evidence |
|---|---|
| oeis-a304523.R1.H1 | Exactly the conjecture through 10,000. Signed 12540 and legacy PR 187782 already filed. |
| oeis-a237721.R1.H1.R1.H1 | The square-root conversion for the Schoenfeld bound had a seemingly clear legacy path. The exact desk recorded DONE at 1151389, and signed 13333 confirms the filing. |
| oeis-a083139.R1.H1 | The reduction explicitly identifies the existing proof for A083137. The canonical A083137 file exists and the signed queue already lists the target. |
| LennonPittel.lennon_pittel_conjecture.R2.H2.R1.H2.R1.H1 | The Nat.log-to-Real.log bound is an approachable scale change. A signed filing already occupied its path. The parent desk also identified a previous full formal result. |
| OeisA120424.conjecture2.R1.H1 | At M=14 its witness must satisfy 14<n≤14. This was already identified and Lean-checked in parent desk 768504 and reported again at 783315. An empty child desk would have missed it. |
| OeisA238902.conjecture_1.R1.H1 | Exactly Sun's finite range through 200,000. The step desk documents 2,794 witness intervals and a largest endpoint of 16,052,513,428, with existing kernel-sieve implementation exceeding available memory. It needs a substantially different prime counter. |
| oeis-a057905.R1.H1 | Membership asserts that 7,373,170,279,850 is not a sum of four positive cubes. Desk 495751 points to the published exact computation, and 569083 records the difficulty of short formal certification. |
| mo-197878 | The registered displayed statement concerns closed balls in a real interval; the MathOverflow original asks for a bound for general d-dimensional convex polytopes. An interval argument would resolve only the one-dimensional specialization. The original desk already cites the general convex-body literature. |
| oeis-a394410.R1.H1 | Earlier indices' primality certificates are present in the reduction. The exact remaining quotient has around 6.37 × 10^62 decimal digits according to desk 723153. |
| Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R3.H2.R2.H1 and oeis-a379399.R1.H1 | The carry-lifting lemma and the finite cube-count example already had exact PRs 121640 and 111351 respectively. |

The primorial, unitary-perfect-number, prime-gap and recurrence leaves had additional unbounded quantifiers or open arithmetic conditions. Simple-root examples that did have an exact proof elsewhere or a scope discrepancy were not promoted.

The canonical pin was committed at 00:50:50 UTC. The parent's last prior native absence check was at 00:59:17, and the attempted 01:28 refresh timed out with exit 124 and cleared FETCH_HEAD. Historical file presence was checked against the explicit commit. The legacy pending index was stamped 00:24:25.451 UTC. This bounded result does not establish absence at later upstream heads.
