## Proposed question

Does the set of positive integers $n$ satisfying $n-\chi(n)>\varphi(n)$ have a strictly positive ordinary natural density? Here $\varphi$ is Euler’s totient and $\chi(n)$ is the alternating sum of all positive divisors in decreasing order, beginning with $+n$. Shreyansh Jaiswal’s OEIS entry records this expectation. The observed value near $0.08$ is a numerical estimate. [OEIS A382837](https://oeis.org/A382837/internal) · [Divisor convention in A071324](https://oeis.org/A071324)

## Prior disclosure and classification

**A complete proof was public before this catalogue proposal.** The written argument appeared in math-work PR 85. PR 93 merged the modular proof at `c9334874d956662757ae2501ca9ce6a6ec620234`, and PR 103 merged its standalone version at `257d72d88cffb0284fb79d722fcf86bd7e2c0e8d`. The Lean theorem proves the existence of $\delta>0$ such that the frequency among $1\le n\le N$ tends to $\delta$ as $N\to\infty$. The research kernel check audited its transitive axioms as `propext`, `Classical.choice` and `Quot.sound`. [Manuscript](https://github.com/tharunekam/math-work/pull/85) · [Modular proof and receipt](https://github.com/tharunekam/math-work/pull/93) · [Standalone proof and receipt](https://github.com/tharunekam/math-work/pull/103)

Ivan N. Ianakiev recorded that every positive multiple of $210$ qualifies. That progression gives a lower bound of $1/210$ once a density limit exists. The Lean proof establishes convergence and certifies a lower bound of $1/40320$ from the multiples of $8!$. KoaOkano’s earlier proof for `oeis-a382837` addresses the distinct question about infinitely many pairs with each prescribed even gap. [OEIS attribution](https://oeis.org/A382837) · [Even-gap proof](https://github.com/lefttosolve2/open-math-agents/pull/20036)

I am requesting a human decision on catalogue eligibility and the appropriate classification in light of the public proof, including whether the result belongs in a known-results track. Priority remains open to correction. The proposal process requires at least 48 hours open, three qualifying independent approvals of the current version, no qualifying objection, and no maintainer hold. If the proposal merges, a faithful Lean statement has to be reviewed and merged before a dependent proof can be filed. [Community proposal policy](https://lefttosolve.com/propose)

## Proposal file and check

This proposed change adds only `content/proposals/oeis-a382837-positive-density.json`. The unmodified official format and duplicate validator passed at canonical commit `bfea716eb2a6808ab6c3382a016dde96352682da` using all four catalogue inputs and every proposal in that snapshot. The candidate SHA-256 is `fe7bbace5be592f08b6bd5a6f3a22b14202f0fe5e606be785890d472789a9cc8`. The validation result covers the candidate format, the ID and the normalized title. [Actual validator run](https://github.com/tharunekam/math-work/actions/runs/47279747656/job/144862153231)
