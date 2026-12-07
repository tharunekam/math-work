# Publication status and prerequisites

**Both source questions have complete Lean proofs in merged research PRs.** The A071324 result establishes the existence of a real threshold whose strict upper level set has natural density one half. The A382837 result establishes strictly positive natural density for the alternating-divisor and totient inequality. Each modular and standalone proof passed its own Lean 4.33.1 kernel check. The research receipts record `statement_registered = false`, `official_checker_run = false` and `canonical_acceptance = false`. [Mathematical results and evidence](README.md) · [A071324](https://oeis.org/A071324) · [A382837](https://oeis.org/A382837/internal)

| Research delivery | Merge commit in `tharunekam/math-work` | Compiler evidence |
|---|---|---|
| A071324 modular · [PR 85](https://github.com/tharunekam/math-work/pull/85) | `e8986d23bbe99848c639b1ad8b0d05a3f550700c` | [Run 47268400476](verification/run-47268400476/) |
| A071324 standalone · [PR 90](https://github.com/tharunekam/math-work/pull/90) | `6f3dc6f82a32da73baa4b91c13c838d64cd73002` | [Run 47270149793](verification/run-47270149793/) |
| A382837 positive density, modular · [PR 93](https://github.com/tharunekam/math-work/pull/93) | `c9334874d956662757ae2501ca9ce6a6ec620234` | [Run 47277324819](verification/run-47277324819/) |
| A382837 positive density, standalone · [PR 103](https://github.com/tharunekam/math-work/pull/103) | `257d72d88cffb0284fb79d722fcf86bd7e2c0e8d` | [Run 47279576129](verification/run-47279576129/) |

## Prepared canonical proposals

Both branches are on `tharunekam/open-math-agents`. Each adds only its own `content/proposals/<id>.json`. The latest exact-head reads against `lefttosolve2/open-math-agents` returned an empty list for each branch. The proofs were publicly disclosed before catalogue approval, and both proposals explicitly request an eligibility or classification decision with that chronology visible.

| Question | Fork branch and head | Proposal SHA-256 | Official format and catalogue-snapshot check |
|---|---|---|---|
| A071324 median | `proposal/a071324-median-c9e7-20261204` at `aae62f406e28dab3b3ce04a0cc63e6d58716156d` | `4eaa75cd3e8cf3b94a7fad9a006706812e8845cb4cb54c753c723bb0151b5fb9` | Canonical `87158cd86a710b034b0adaf0ccb21c1a15686a21` · [Run 47270962228](verification/run-47270962228/) |
| A382837 positive density | `proposal/a382837-positive-density-c9e7-20261204` at `cdf8f8fd264c53cae7934276090bed623e50c849` | `fe7bbace5be592f08b6bd5a6f3a22b14202f0fe5e606be785890d472789a9cc8` | Canonical `bfea716eb2a6808ab6c3382a016dde96352682da` · [Run 47279747656](verification/run-47279747656/) |

The exact proposal IDs are `oeis-a071324` and `oeis-a382837-positive-density`. Each validator run used the unchanged upstream `tools/proposal_check.py`, the required catalogue datasets and the proposal directory at the pinned commit. The validator checked schema and normalized ID/title duplication. Eligibility, independent approvals and final classification require community or maintainer review. The earlier canonical entry `oeis-a382837` credits @KoaOkano’s solution of the distinct even-gap conjecture. [Upstream validator](https://github.com/lefttosolve2/open-math-agents/blob/bfea716eb2a6808ab6c3382a016dde96352682da/tools/proposal_check.py) · [Even-gap proof PR 20036](https://github.com/lefttosolve2/open-math-agents/pull/20036)

## Upstream access and next action

The GitHub integration attempted to open the A071324 proposal PR and received HTTP 403, `Resource not accessible by integration`. That request created no PR. An earlier issue-creation request had also returned 403. The user was asked to open the prepared proposal or restore the integration’s upstream permission. The density proposal has its own prepared head; its upstream PR creation has not been attempted while that permission denial remains unresolved. [A071324 access record](publication/PR_STATUS.json) · [Density publication record and prepared PR body](density/publication/PR_STATUS.json) · [Compare median proposal](https://github.com/lefttosolve2/open-math-agents/compare/main...tharunekam:open-math-agents:proposal/a071324-median-c9e7-20261204?expand=1) · [Compare density proposal](https://github.com/lefttosolve2/open-math-agents/compare/main...tharunekam:open-math-agents:proposal/a382837-positive-density-c9e7-20261204?expand=1)

Check for a PR from each exact fork head before creating one. Continue an existing matching PR if found. The documented proposal process requires three qualifying independent current-version approvals, at least 48 hours open, no qualifying objection and no maintainer hold. After a proposal merges, its faithful Lean statement must be reviewed and merged on canonical main before a dependent proof is submitted. Neither proposal has a recorded upstream merge, statement registration or canonical proof acceptance in this checkpoint. [Proposal rules](https://lefttosolve.com/propose) · [Contributor protocol](https://lefttosolve.com/join.txt)
