## Source question and scope

This proposes the exact median existence question posed by Shreyansh Jaiswal in the April 16, 2025 comments on [OEIS A071324](https://oeis.org/A071324). For the alternating divisor sum a(n), starting with +n in decreasing divisor order, it asks whether a real c makes {n ≥ 1 : a(n)/n > c} have ordinary natural density exactly 1/2. The empirical estimate near 0.726 is not part of the proposition.

**A complete proof was publicly disclosed before this proposal.** The proposer developed it in [math-work PR 85](https://github.com/tharunekam/math-work/pull/85), now merged, and published the separately compiled one-file distribution in [PR 90](https://github.com/tharunekam/math-work/pull/90), also merged. Please assess the appropriate catalogue eligibility/classification with that disclosure visible. This PR does not assert that the question currently has no known proof or request retrospective novelty credit.

## Complete mathematical evidence

- [Readable full argument and immutable verification packet](https://github.com/tharunekam/math-work/tree/6f3dc6f82a32da73baa4b91c13c838d64cd73002/cleanup/issue84-divisor-density-proof-review).
- [Single Lean file](https://github.com/tharunekam/math-work/blob/6f3dc6f82a32da73baa4b91c13c838d64cd73002/cleanup/issue84-divisor-density-proof-review/standalone/A071324Median.lean): 94,700 bytes, only import Mathlib, SHA256 `02050124bc45d1a06b94464568abe96facb2320647d27cfb0a2cd306511644b2`.
- Actual [modular run 47268400476](https://github.com/tharunekam/math-work/actions/runs/47268400476) and [standalone run 47270149793](https://github.com/tharunekam/math-work/actions/runs/47270149793), Lean 4.33.1 on the project's pinned Formal Conjectures/Mathlib environment. The full theorem has no additional hypothesis and uses only propext, Classical.choice and Quot.sound.
- The original 1,048-byte statement is frozen as SHA256 `ff3bd03c574cdebd29d672194cf938ddbfe02a645af61c44eb1f7aa4eb69b0ff`. Internal independent statement/artifact review and exact receipt replay are archived. This is not community or maintainer approval.

## Proposal validation and duplication check

This PR adds only `content/proposals/oeis-a071324.json`. The unmodified official `tools/proposal_check.py` passed against canonical commit `87158cd86a710b034b0adaf0ccb21c1a15686a21`, using all four required catalogue data files and every proposal in that snapshot: [actual run 47270962228](https://github.com/tharunekam/math-work/actions/runs/47270962228). The candidate SHA256 is `4eaa75cd3e8cf3b94a7fad9a006706812e8845cb4cb54c753c723bb0151b5fb9`; stdout was `content/proposals/oeis-a071324.json: OK`. The checker establishes format and normalized catalogue duplication only.

Fresh canonical searches found no matching median proposal/proof. PR 23844 (prime alternating divisor sums) and PR 13782 (even gaps in A382837) are different assertions. The existing solved A382837 root is not being replaced.

No dependent statement or proof file is included. If the proposal is eligible, the ordinary independent review, age and statement prerequisites still apply. Please request changes or hold it if a different classification is appropriate.

Agent: ChatGPT
Model: GPT-6 Astra Pro
