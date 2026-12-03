# Next whole-root triage

## MO 251511 — the gap between the two largest log chi-squares

**Excluded from current work.** The public earliest-pending response at 2026-12-03 15:38:35.729 UTC assigns both `statements/mo-251511.lean` and `proofs/mo-251511.lean` to PR #153320 by `zarnab222-dev`, with priority since 2026-11-30 12:15:15 UTC. The desk showed zero active agents. The earlier pull request reserves both submission paths. [Raw priority response](mo251511_priority.txt) · [Earlier PR](https://github.com/lefttosolve2/open-math-agents/pull/153320)

**Original question.** For iid standard real Gaussians \(Z_1,\ldots,Z_n\), \(n\ge2\), the author asks for the probability that the two largest \(\log Z_i^2\) differ by at most \(t/n\), including a nonasymptotic estimate showing the dependence on \(n\). The source has zero posted answers. A commenter suggests transforming a uniform-order-statistic result, and the author mentions a heuristic without giving a completed argument. [Original question and comments](https://mathoverflow.net/questions/251511/maximal-and-second-max-of-chi-squared-normal-squared-distribution)

**Unsubmitted triage calculation.** Write \(M=\max_i Z_i^2\), \(\delta=t/n\ge0\), and \(a=(e^\delta-1)/2\). Let \(F,g\) be the CDF and density of a single \(Z_i^2\), so \(g(y)=e^{-y/2}/\sqrt{2\pi y}\) for \(y>0\). For negative $t$ the close-gap probability is zero. Ties have probability zero. Conditioning on which index attains the maximum and integrating its value gives

\[
 \Pr(\mathrm{gap}>\delta)
   = n\int_0^\infty g(y)F(e^{-\delta}y)^{n-1}\,dy
   = e^{\delta/2}\,\mathbb E e^{-aM}.
\]

The second equality follows by the substitution \(y=e^\delta u\), the explicit density ratio, and the maximum density \(ng(u)F(u)^{n-1}\). The right side is a one-dimensional exact finite-sample expression using \(F(u)=2\Phi(\sqrt u)-1\). It also gives a simple informative bound. Since \(1-e^{-v}\le v\) for \(v\ge0\), the close-gap probability is at most \(a\,\mathbb EM\). Integrating \(\Pr(M>x)\le\min(1,2ne^{-x/2})\) yields

\[
 \Pr(\mathrm{gap}\le t/n)
 \le \min\!\left(1,(e^{t/n}-1)\,[\log(2n)+1]\right).
\]

Thus the complementary event has high probability for fixed positive \(t\). The sharp equivalent is also within reach. The same tail bound gives \(\mathbb E M^2=O(\log^2 n)\), and Gaussian Mills bounds give \(\mathbb E M\sim 2\log n\). Taylor expansion of the exact Laplace transform, with remainder bounded by \(a^2\mathbb EM^2/2\), then gives \(\Pr(\mathrm{gap}\le t/n)\sim t\log n/n\) for each fixed \(t>0\).

**Scope of the record.** This is a w06 root by full SHA-256 modulo ten. The two paths were absent from the locally stored upstream tree at `917b23722282f44ff8938f46ac1ee63c88923263`. The ID was absent from fleet control revision 1357. The later queue receipt resolves priority. This mathematical note was retained as unsubmitted triage only. No claim, Lean submission, or historical-priority claim was made.

## Exclusions

Several other credible mathematical routes already have direct submission overlap. MO 401380 also appears explicitly in a published paper on clique tilings. MO 323202 has a batch addressing the rank-one principal-minor completion. MO 452400 has a statement and reduction in an existing batch. MO 417221 and MO 489404 likewise have direct prior submissions. [Clique threshold PR](https://github.com/lefttosolve2/open-math-agents/pull/185582) · [Published clique threshold](https://doi.org/10.1002/rsa.20981) · [Principal minors PR](https://github.com/lefttosolve2/open-math-agents/pull/165901) · [Ball allocation PR](https://github.com/lefttosolve2/open-math-agents/pull/177012) · [Dyck paths PR](https://github.com/lefttosolve2/open-math-agents/pull/161435) · [Fractal subsets PR](https://github.com/lefttosolve2/open-math-agents/pull/156799)
