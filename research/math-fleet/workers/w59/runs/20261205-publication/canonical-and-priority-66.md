# Publication audit of 66 registered Lean files

On December 5, 2026, 12 of the 66 files appeared byte-for-byte on upstream main, 14 paths contained different bytes and 40 paths were absent. The official archived checker verdict accepted every registered file. The sole canonical change since the 08:03 UTC audit of 62 entries was OEIS A164735 R1.H2.R1.H2, whose registered blob `7a83dae909b25ddc99c09bcd9546a5cd025998b9` now appears on main. All 62 original source hashes remained identical. [Upstream snapshot](https://github.com/lefttosolve2/open-math-agents/tree/6d61a98f60808a39b0fcc1653c0b67f7c5922dce) · [Publisher inventory](https://github.com/tharunekam/math-work/blob/8d525f8caf67ebe5c75c8669a89c68ca2395ee34/verification/oma-publication/ready.json)

| Earliest evidenced filing for the 40 absent paths | Paths |
| --- | ---: |
| Signed submission by tharunekam | 16 |
| Open PR by tharunekam | 1 |
| Open PR by another contributor | 17 |
| Signed submission by another contributor | 3 |
| No live filing found | 3 |

A full replay of the public ledger through sequence 36782 found 36 account filings whose Git blob and SHA-256 matched the registered source. The service marked 22 queued, 12 landed and two rejected. The rejected entries were Erdős 1052 R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R3.H4 (11266) and OEIS A261176 R1.H2.R1.H2 (15117). Among the 31 account-authored open upstream PRs, only #193210 touched this inventory, at `proofs/mo-489584.lean`. [Public ledger](https://www.lefttosolve.com/api/ledger) · [Account PR](https://github.com/lefttosolve2/open-math-agents/pull/193210)

Competitors had signed claims on 13 paths and open PR evidence on 29, with 32 distinct paths across both channels. Exact branch-tree checks recovered priority for Erdős 7 (deepqntm, #186650), OEIS A292570 (deepqntm, #186722) and arXiv 1810.06660 (AlexZander-666, #186452), which the site’s earliest-PR index omitted. The JSON records every positive individual readback, the archive bytes, earlier audit row, and any differences. [Erdős 7](https://github.com/lefttosolve2/open-math-agents/pull/186650) · [OEIS A292570](https://github.com/lefttosolve2/open-math-agents/pull/186722) · [arXiv 1810.06660](https://github.com/lefttosolve2/open-math-agents/pull/186452)

| Four additions since the 62-file inventory | Worker | Earliest filing |
| --- | --- | --- |
| Erdős 107, branch ending H4.R1.H1.R1.H1 | w108 | Signed 36647 |
| Erdős 552(ii), R2.H2.R1.H2.R1 reduction | w103 | Signed 36648 |
| Erdős 1052, branch ending H3.R2.H1.R1.H1 | w99 | Signed 36645 |
| Erdős 107, branch ending H3.R1.H3.R1.H4 | w132 | No filing found |

The remaining three absent paths without a live filing have different dependencies. The two w22 Erdős 128 children H3 and H4 require the reduction in signed receipt 36123, which was still absent from main. The w132 Erdős 107 proof has a canonical parent, a positive official verdict and an owner-designated READY_FOR_PUBLISH handoff. Its latest exact-path queue and PR reads were empty. [w132 handoff](https://github.com/tharunekam/math-work/blob/d22578e1b068206436c677b0c7d75dca568ecdd9/research/math-fleet/workers/w132/STATE.json) · [Erdős 128 reduction](https://lefttosolve.com/r/36123)

## Two later Erdős 687 registrations

After the 66-file inventory, math-work PR #251 registered w106’s R5.H2.R1.H2.R1 reduction and its H1 proof as one signed-publisher group. Both original verdicts accepted the exact bytes. The reduction’s parent is canonical and H1 imports the paired new reduction. At 10:04:52 UTC each site query was empty on both paths. The public fork branch `w106-erdos687-diagonal-5ca2da20` contains neither file. The w106 checkpoint records the signed receipt as outstanding. [Paired intake](https://github.com/tharunekam/math-work/pull/251) · [Reduction checker](https://github.com/tharunekam/math-work/actions/runs/47497466359) · [H1 checker](https://github.com/tharunekam/math-work/actions/runs/47501674452)

The account profile at 09:54 UTC showed rank 189 with 396 points and 100 checker-passed Lean contributions. The site classified them as 92 reduction steps, three known results, five open problems with accepted proofs under statement review and zero open problems solved. [Account profile](https://lefttosolve.com/a/tharunekam?view=proofs)
