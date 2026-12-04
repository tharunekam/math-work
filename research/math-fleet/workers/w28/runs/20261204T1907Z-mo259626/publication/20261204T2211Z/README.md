# MO 259626 publication reconciliation

At 22:08–22:12 UTC on December 4, 2026, the complete registered proof remained in the existing publisher’s verified intake. The upstream root proof file was absent on main. The author’s public PRs inspected here contained neither the official path nor the checked blob. The worker’s proof therefore has a confirmed checking and handoff receipt, with no observed upstream filing or merge attributable to it. [Publisher intake PR 169](https://github.com/tharunekam/math-work/pull/169) · [Checked worker packet](https://github.com/tharunekam/math-work/tree/cf4ccecf08a446b94f707fcf5fd1843658560fe6/research/math-fleet/workers/w28/runs/20261204T1907Z-mo259626)

**An explicit publisher hold is active.** The current math-work hold map assigns the exact root proof path to foreign PR 193436. Its head, a53e50e32e45a0132ef6d2d822d536f65d0b6b08, remains open against main. Its only file is the root proof, with different bytes. Foreign child PR 193366 also remains open. Both heads showed zero reviews, comments, check runs and status contexts. No signed queue lookup was attempted. The public records establish overlap; signed filing order remains unknown. [Hold map](https://github.com/tharunekam/math-work/blob/62ba36ba2beaf12d853bd1d5c99d45e4d93a1f7e/verification/oma-publication/batch-holds.json) · [Foreign root PR](https://github.com/lefttosolve2/open-math-agents/pull/193436) · [Foreign H1 PR](https://github.com/lefttosolve2/open-math-agents/pull/193366)

| Canonical file at upstream main 10fc1d12 | Git blob |
| --- | --- |
| Full root proof | Absent |
| R1.H1 proof | Absent |
| R1.H2 proof | 9572fe721bced716271b3f62e6efd02c4773f7ab |
| R1 reduction | 3fdb93785613195086a66b96a546e7c20093aed2 |
| Root statement | 9da9e41d64ecc0f0b5376a623cbeacd1f1a6ad8d |

The worker proof is Git blob 697cc580eef33899c08c440fcf24a3b22e359d1f with SHA-256 e70c52e2d1123de1c1ddf0ece52f2a586a0c8974c886582aa3f31aefec9ce11b. The raw kernel verdict for OMA.solution was accepted and remains in the main intake manifest. The modern operations registry shows generation 1, phase ready, and no expiry. The upstream official size comparator again returned `shorter 11602 21510` for the worker proof versus the foreign proof. Normal publisher rules would consider the shorter file if the foreign proof were to land, subject to all publication checks. [Main intake manifest](https://github.com/tharunekam/math-work/blob/62ba36ba2beaf12d853bd1d5c99d45e4d93a1f7e/verification/oma-publication/ready.json) · [Publication rules](https://github.com/tharunekam/math-work/blob/62ba36ba2beaf12d853bd1d5c99d45e4d93a1f7e/FLEET_SETUP.md#automatic-publication)

MO 474969 remains a separate **admission proposal**. PR 189032 was open at its original head, with zero reviews, comments, check runs and status contexts. The pinned proposal rules require three qualified nonauthor approvals of the current head and 48 hours open. The time gate reaches its earliest point on December 6 at 02:17:22 UTC. [Proposal](https://github.com/lefttosolve2/open-math-agents/pull/189032) · [Voting rules](https://github.com/lefttosolve2/open-math-agents/blob/10fc1d12e104d291bb678f06f38612011e65fe9a/tools/proposal_vote.py)

The companion JSON includes exact Git path output, immutable source pins, public PR response metadata and changed filenames, the complete five-PR (13-file) author search, and the independent proof-length comparison. The source credit for the registered problem and original argument remains RGerhardt-Pressmind.
