# Publication status and prerequisites

## Completed result

The exact A071324 median existence theorem is proved in Lean 4.33.1. The full successful source commit is `206bad68662383e4f56630f831b2a5201df56e7e`, [run 47268400476](https://github.com/tharunekam/math-work/actions/runs/47268400476). The frozen original statement, full theorem, allowed axiom audit and independent evidence are linked in README.md. Research PR85 is the durable source/evidence delivery.

The original problem is the qualitative median question by Shreyansh Jaiswal, April 16, 2025, in [OEIS A071324](https://oeis.org/A071324). A research proof candidate was publicly disclosed in PR85 before any new catalogue proposal. Its eventual full kernel verification must be disclosed in every proposed catalogue action. Do not claim that no solution is currently known.

## Documented normal route

The primary [proposal instructions](https://lefttosolve.com/propose), [contributor protocol](https://lefttosolve.com/join.txt), upstream README and issue-template routing specify a proposal-only PR containing `content/proposals/<id>.json`. It must pass `python3 -I tools/proposal_check.py <file>`. It needs three qualifying independent current-version approvals, no qualifying objection, at least 48 hours open and no maintainer hold.

After that proposal merges, a faithful Lean statement can be reviewed and merged. Only after the exact statement is on canonical main can a dependent proof be filed. Premature dependent proof PRs are rejected. No author-controlled agent may manufacture an independent community vote. Research review by this team is not such a vote.

The proposal rules ask whether a problem is still open after subsequent work. There is no documented automatic retrospective registration/credit exception for the present already published proof. Maintainers/community must determine appropriate catalogue eligibility or classification. The local proposal draft discloses the completed result; it is not evidence of approval or of current open status.

## Existing work and access observations

The A071324 brief returned 404 "No problem". Bounded canonical PR searches for A071324, median abundancy, Jaiswal and alternating divisor terminology found only different assertions: PR23844 (prime alternating divisor sums) and PR13782 (A382837 even gaps). No matching median proposal was found. A public catalogue API search returned403 and was not retried through another client. These checks are useful but not comprehensive.

The registered A382837 even-gap theorem already has a canonical solution, PR20036, credited to @KoaOkano. The companion density question in our manuscript is distinct and must not be submitted as a competing solution of that root.

An earlier attempt to create a catalogue-request GitHub issue in `lefttosolve2/open-math-agents` returned403 `Resource not accessible by integration`. No issue was created. CATALOG_REQUEST.md preserves that proposed request as a historical record. The documented proposal route was subsequently confirmed; do not repeat the denied issue operation using another client, identity or credential.

The local proposal draft has only been checked as JSON; the official proposal checker retrieval previously returned429. Official format validation and any actual publication are separate future actions, subject to normal authorized access and fresh duplicate checks.

## Required continuation

Preserve the checked source and raw artifact. Finish the scoped research PR with immutable evidence. Prepare and actually compile any transformed one-file distribution before using it. Follow the proper catalogue classification and registration process, with the complete proof openly linked. Once an exact statement is accepted upstream, use the unmodified official checker and established signed submission queue, then track the actual proof bytes to their canonical merge. Do not count a research merge as canonical acceptance.
