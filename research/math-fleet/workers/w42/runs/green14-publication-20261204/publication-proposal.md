# Proposed canonical batch

Status: candidate complete H2 source awaiting its own official checker receipt. No upstream PR has been opened.

Submission repository: `tharunekam/open-math-agents`

Branch: `batch/w42-green14-h2-and-cases-20261204`

Base: `7d709da61b9f54d236127fe217cfd46d6ebdb04f`

Head: `46d692f6939da8de2780032c30116a45d18e5ae6`

## Proposed title

[batch] Prove Green14 W(3,15) endpoint case H2 and reduce H3/H4

## Proof summary

The complete H2 proof exhausts the four color cases at positions 85, 87 and 89. It reuses one copy of the archived bitmask certificate soundness development and includes all four complete endpoint certificates. The final theorem has the exact registered H2 type, with no remaining hypothesis or hole. H3 and H4 retain four smaller obligations each; their existing checked reductions split the next color cases.

The checked source components originated in the preserved signed Green14 batch; their shared parent has already landed canonically. Source attribution to the earlier merged midpoint checker is retained. The standalone assembly was independently compared to all five immutable source blobs, the original verdicts and the canonical target, then deterministically rebuilt.

The clean branch has one commit and exactly three added Lean paths. Research files and receipts stay in math-work. Add the fresh official run, exact per-file verdict links, pinned toolchain and allowed axiom audit before posting. After an ambiguous PR creation, search for the exact head before retrying.
