# Independent review and publication handoff

This packet completes an internal review of previously saved w07 work. It contains a new independent derivation of the complete registered A280430 generating-function theorem, a scope audit of the checked Nikoghosyan child, and exact public submission evidence. It does not establish a new first-solver claim or an upstream merge.

The review has its own `cleanup:w07-proof-review-20261204` claim under the [exact-task operations procedure](https://github.com/tharunekam/math-work/blob/077a96f176e41c2ffc035f47c2790c2b5389d4bc/ORCHESTRATION.md). Claim commit: [`2847da0`](https://github.com/tharunekam/math-work/commit/2847da083ee1db7303a079d95268d5bbe8fe3cae). The separate legacy w07 generation 20 remains with its existing owner. No legacy worker branch, mathematical target lease, publication intent, or signed submission is transferred by this review.

## Mathematical result: A280430

For every nonnegative index $j$, put $K=\lfloor 2j/3\rfloor$. The registered sequence is

$$a_j=(j-1)F_{K+3}-2F_{K+2}+2K+6.$$

The reviewed proof establishes the full ordinary generating function

$$\sum_{j\ge0}a_jx^j=\frac{2+2x+3x^2-7x^3-9x^4-6x^5+14x^6+12x^7+7x^8-7x^9-6x^{10}-3x^{11}+x^{13}+x^{14}}{(1+x+x^2)(x-1)^2(x^6-3x^3+1)^2}.$$

The [independent derivation](proof-review/a280430/derivation.md) splits the sequence into three residue classes, computes each generating function, and verifies the polynomial identity. The [Lean source](proof-review/a280430/proof.lean) uses a universal Fibonacci recurrence and sixteen initial coefficients to prove all indices. Its SHA-256 is `e2cd64e93fc1762d47cb44f0ba820a0ebad0f5acca44e481467a562d91dd2362`.

The exact [archived official verdict](proof-review/a280430/official-verdict.json) is accepted with axioms `propext`, `Classical.choice`, and `Quot.sound`. The [nonauthor review](proof-review/a280430/independent-review.json) passed. The reviewer checked the complete source, statement and receipt digests and independently recomputed the three symbolic series. The checker was not rerun in this review session.

Scope: the published word-length formula is an input. This is the complete registered generating-function root, not a separate derivation of the string-duplication maximum from the combinatorial rules. Earlier [PR 115476](https://github.com/lefttosolve2/open-math-agents/pull/115476) and [signed receipt 8283](https://lefttosolve.com/r/8283) block a new first-filing claim. The stale fleet stage is `kernel_checked`; the later accepted archive verdict must not be converted into invented clean-head evidence.

## Existing submissions

The two raw public submission responses were read on December 4 at 00:23:55–56 UTC. Each listed receipt was still `queued`, and its digest matched the saved proof. The API's top-level intake count `accepted` is distinct from the per-proof queue state.

| Exact target | Receipt | Observed state |
| --- | --- | --- |
| `Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1` | [14559](https://lefttosolve.com/r/14559) | queued |
| `oeis-a101406.R1.H1` | [11276](https://lefttosolve.com/r/11276) | queued; earlier competing PR 186835 remains relevant |
| `oeis-a185046.R2.H1` | [11277](https://lefttosolve.com/r/11277) | queued |

The [publication reconciliation](publication-reconcile/w07-publication-reconciliation.json) records the eight reviewed artifacts and their exact prior filings. [Raw Nikoghosyan receipt](publication-reconcile/latest/180f504c5a38d410564b6c13.json) · [Raw batch receipt](publication-reconcile/latest/5d8552b46dfc9f5a11686e8b.json). The batch also contains other workers' files; this review does not take responsibility for them. No reviewed w07 proof matched canonical main at `9992fa76063be6acf2ee77cab39b362f7ec1d787`.

A separate [ready-queue priority audit](publication-reconcile/ready-queue-priority.json) found earlier competing filings for the three oldest ready records: `oeis-a162657.R1.H1.R1.H2`, `arxiv-1810.06660.R2.H1.R1.H2.R2.H1`, and `Erdos7.erdos_7.R3.H4`. All three historical accepted receipts match the publisher intake digests. The report distinguishes verified changed-file paths from a batch-manifest match where a diff was rate-limited. It does not establish whether a later canonical revision has newly integrated one of these proofs. Reconcile these records before treating them as available for another submission.

The [Nikoghosyan scope review](proof-review/nikoghosyan-scope.md) verifies the complete registered child $|C|\ge(p+2)(\delta-p)$ and compares it with the published 2009 theorem. The sibling H2 retains the finite-order Bondy difficulty. The Bondy root remains unresolved by this child.

## Candidate exclusions and verification support

The [selection decision](next-obligation/decision.md) and [machine-readable evidence](next-obligation/selection-exclusions.json) preserve the screened targets, aliases, prior proofs, prize terms and remaining mathematical gaps. The cash-prize roots were not solved. The Green14 mask 52286 has an earlier credited SAT computation with a 112 MB textual LRAT trace; a compact accepted Lean certificate was not produced. The [admission record](next-obligation/green14-h4/admission.md) and [kernel feasibility review](proof-review/sat-feasibility/review.md) explain the remaining certificate problem.

[Verification support](support/README.md) preserves a prepared, inactive hosted-checker driver and its offline fixture. Only source preparation was tested. The local Mathlib restore was partial and was stopped before disk exhaustion; neither the partial runtime nor the fixture is an official proof receipt.

## Integration and next action

Merge this scoped review packet into `tharunekam/math-work`. Existing owners continue tracking the three exact signed receipts; they must record an actual canonical merge before declaring acceptance. Keep the earlier-file holds for A280430, A265733 and A292570. Any new proof development requires a separate eligible exact-task claim and a fresh source/priority check.

[STATUS.json](STATUS.json) binds the claim, source heads, outcomes and next action. [manifest.json](manifest.json) lists every included file's size and SHA-256. Only the failed local acquisition label was omitted from two coordination summaries; the proof, official verdict, public signed receipts and independent review bytes are preserved exactly.
