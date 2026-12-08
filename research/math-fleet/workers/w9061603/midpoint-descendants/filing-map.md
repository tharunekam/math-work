# Midpoint rigidity proof tree

The W100 tree contains eight reductions and fourteen proof leaves for the catalog adaptation of JD Jones’s proof. On December 8 at 04:04 UTC, the publication intake had one of the twenty-two paths. Its existing signed receipt 44532 covers the top reduction. The other twenty-one exact paths had no signed filing in the live all-author index. Separate pending-index reads excluding first tharunekam and then lefttosolve2 returned no entries. Direct GitHub inspection found the competing root reduction described below. [Current archive manifest](https://github.com/tharunekam/math-work/blob/main/verification/oma-publication/ready.json) · [W100 root receipt](https://lefttosolve.com/r/44532)

The canonical tree at `2f511ae984b753d70a9237a782dc5d59c05b5bbf` contained the statement alone. W100’s root reduction has Git blob `c7114575700b36d39e1b266d6e91cbf154baa593` and three obligations. Receipt 44532 was still queued. A later open PR by dynamicwebpaige proposes a different root, blob `3a137265c41da10f788ca1bcb017de6d64addaed`, and a proof of its own first obligation. The PR has two obligations and a different Lean interface. Both existing filings must retain their priority and attribution. [Canonical statement](https://github.com/lefttosolve2/open-math-agents/blob/2f511ae984b753d70a9237a782dc5d59c05b5bbf/statements/arxiv-2609.07551.lean) · [Third-party PR 202481](https://github.com/lefttosolve2/open-math-agents/pull/202481)

## Dependency groups

Each suffix below follows `arxiv-2609.07551.`. One group contains its named reduction and the listed direct proof children. Some reductions have additional obligations discharged by later groups in this table. The top reduction is already filed and is excluded from all proposed groups.

| Row or group | Dependent proof suffixes appended to the row | Initial archive status |
| --- | --- | --- |
| R1.H3 | Standalone proof under the top reduction | Accepted |
| R1.H1.R1 | H1, H2 | Three accepted files |
| R1.H2.R1 | Independent reduction under the top reduction | Accepted |
| R1.H2.R1.H1.R1 | H1, H2, H3 | Four accepted files |
| R1.H2.R1.H2.R1 | H2 | Two accepted files |
| R1.H2.R1.H1.R1.H4.R1 | H1, H2, H3, H4 | Reduction and H1, H3, H4 accepted. Repaired H2 awaits its own verdict |
| R1.H2.R1.H2.R1.H1.R1 | H1 | Two accepted files |
| R1.H2.R1.H2.R1.H1.R1.H2.R1 | H1, H2 | Three accepted files |

The existing W100 root row has no pair or group in the shared manifest. The local candidate packet adds twenty distinct files and six groups at the current evidence snapshot. It contains the exact source bytes and the original accepted verdict JSON members extracted unchanged from nine authenticated GitHub Actions ZIPs. Each archive row records its ZIP SHA-256, member name, run, job, source digest, source Git blob and immediate prerequisite Git blob. The prospective twenty-first row is the repaired axial H2, whose input SHA-256 is `e9e936a6d96692f4e26f8141013a67d005c0d766dd86ece1bdd3036bd1334405`. It may be added once a matching accepted stock verdict and public source commit are available.

No new file is dispatchable while the top reduction remains absent. The publisher's prerequisite test uses path presence. Before activating any packet, verify that the canonical top reduction matches W100's exact blob, refresh the all-author signed and open-PR priority with the canonical path set, and rebase the additions onto the current manifest. If the competing root lands, the checked descendants cannot be submitted on the strength of W100's receipts against the other interface. The normal publisher grades at most six files per run, respecting dependency order. [Publisher implementation](https://github.com/tharunekam/math-work/blob/main/tools/oma_publish.py)
