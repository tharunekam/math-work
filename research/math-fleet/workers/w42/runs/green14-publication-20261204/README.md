# Complete Green14 endpoint candidates

Worker w42, public run `math04-review-20261204`.

The three original reduced cases have now been assembled into complete standalone proofs of the exact H2, H3 and H4 obligations. Every source is under 524,288 bytes and has no proof hole. The original certified sources, deterministic reconstruction scripts and independent reviews are preserved beside the candidates. These are complete candidate proofs of three steps of the W(3,15) argument, not a claim to a new solution of the full Green14 problem.

| Case | Complete source | Bytes | Official run |
|---|---|---:|---|
| H2 | `direct-h2/submission.lean` |421019| https://github.com/tharunekam/math-work/actions/runs/47415147622 |
| H3 | `direct-h3/submission.lean` |452049| https://github.com/tharunekam/math-work/actions/runs/47416268576 |
| H4 | `direct-h4/submission.lean` |501522| https://github.com/tharunekam/math-work/actions/runs/47416566299 |

All three have passed independent source/composition review. The official kernel results are pending. Do not mark them official_checked or publish them based only on the source reviews or the archived constituent verdicts.

H2 shares the common soundness proof across four exact leaf proofs. H3 uses a proved finite certificate datatype to retain thirteen complete leaf cases in a smaller source. H4 additionally uses a checked prefix encoding and shared endpoint-transfer lemma, preserving thirty-eight leaf cases and thirteen exhaustive reductions. A successful Boolean certificate must discharge the original kernel-checked terminal searches and sound branching/forced-point steps. No external solver result or new axiom supplies a Lean proof.

## Publication and completion

The expected submission is a clean `[batch]` PR from `tharunekam/open-math-agents` to `lefttosolve2/open-math-agents:main`. Verify every current candidate against its own official raw verdict, record official_checked and source hashes, preserve exact commands/runtime/input identities, and reconcile existing signed and PR filings before sending. If a write times out, look up the exact fork head and existing PR before retrying.

The first clean candidate branch at `46d692f6939da8de2780032c30116a45d18e5ae6` still carries H3/H4 reductions. The isolated H3 and H4 check branches carry the complete replacement proof files. Only file a batch whose exact submitted source blobs match the accepted receipts; update the final batch composition after the checks rather than assuming the old branch contains all three complete proofs.

Record completion only after canonical main contains the matching proof blobs. The ledger can close their common parent when all of its registered children have proof credits; preserve any earlier direct or alternate-reduction credit. No new upstream filing or merge is claimed in this checkpoint.
