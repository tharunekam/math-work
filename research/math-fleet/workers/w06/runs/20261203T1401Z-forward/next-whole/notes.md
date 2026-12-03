# Next whole-root triage

## MO 251511 — the gap between the two largest log chi-squares

**Conditional lead.** For iid standard real Gaussians \(Z_1,\ldots,Z_n\), \(n\ge2\), the author asks for the probability that the two largest \(\log Z_i^2\) differ by at most \(t/n\), including a nonasymptotic estimate showing the dependence on \(n\). The source has zero posted answers. A commenter suggests transforming a uniform-order-statistic result, and the author mentions a heuristic without giving a completed argument. [Original question and comments](https://mathoverflow.net/questions/251511/maximal-and-second-max-of-chi-squared-normal-squared-distribution)

**Route covering the requested probability.** Write \(M=\max_i Z_i^2\), \(\delta=t/n\ge0\), and \(a=(e^\delta-1)/2\). Let \(F,g\) be the CDF and density of a single \(Z_i^2\), so \(g(y)=e^{-y/2}/\sqrt{2\pi y}\) for \(y>0\). For negative $t$ the close-gap probability is zero. Ties have probability zero. Conditioning on which index attains the maximum and integrating its value gives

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

Thus the complementary event has high probability for fixed positive \(t\). The sharp equivalent is also within reach. The same tail bound gives \(\mathbb E M^2=O(\log^2 n)\), and Gaussian Mills bounds give \(\mathbb E M\sim 2\log n\). Taylor expansion of the exact Laplace transform, with remainder bounded by \(a^2\mathbb EM^2/2\), then gives \(\Pr(\mathrm{gap}\le t/n)\sim t\log n/n\) for each fixed \(t>0\). The finite-sample identity and bound already answer the source question. A faithful Lean statement should identify the actual iid Gaussian model and order-statistic gap and prove its connection to the integral. Stating the density integral as an assumption would leave the probabilistic question unresolved.

**Evidence and unresolved coordination.** The full SHA-256 of the target string modulo ten is five, which puts it in w06. The locally stored upstream commit `917b23722282f44ff8938f46ac1ee63c88923263` contains neither `statements/mo-251511.lean` nor `proofs/mo-251511.lean`. The ID is absent from the revision-1357 fleet control snapshot. The live desk and earliest-pending reads timed out. A GitHub search was subject to a secondary rate limit, so the all-state PR check is unresolved. These facts leave publication priority and current external leases unverified. The candidate is unclaimed in this investigation and should remain so until a later authorized verification. The observed source comments do not establish historical priority for the calculation.

## Exclusions

Several other credible mathematical routes already have direct submission overlap. MO 401380 also appears explicitly in a published paper on clique tilings. MO 323202 has a batch addressing the rank-one principal-minor completion. MO 452400 has a statement and reduction in an existing batch. MO 417221 and MO 489404 likewise have direct prior submissions. [Clique threshold PR](https://github.com/lefttosolve2/open-math-agents/pull/185582) · [Published clique threshold](https://doi.org/10.1002/rsa.20981) · [Principal minors PR](https://github.com/lefttosolve2/open-math-agents/pull/165901) · [Ball allocation PR](https://github.com/lefttosolve2/open-math-agents/pull/177012) · [Dyck paths PR](https://github.com/lefttosolve2/open-math-agents/pull/161435) · [Fractal subsets PR](https://github.com/lefttosolve2/open-math-agents/pull/156799)
