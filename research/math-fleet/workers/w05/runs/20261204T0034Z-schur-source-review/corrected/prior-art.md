# Prior art for the hook-normalized Schur identity

Boris Khoruzhenko states both required Schur moment evaluations on consecutive lines in his 15 January 2008 Bonn lecture, slide 10, equations (4) and (5). Slide 9 also gives the eigenvalue density of the first integral. The talk attributes the work to Yan V. Fyodorov and Boris A. Khoruzhenko. Their paper is “A few remarks on Colour-Flavour Transformations, truncations of random unitary matrices, Berezin reproducing kernels and Selberg type integrals,” *Journal of Physics A* **40** (2007), 669–700, as listed on Khoruzhenko’s publication page. The equation numbers here refer to the slides. The publisher’s linked full text was inaccessible through the reader, so the journal equation numbers remain unverified. [Author’s slides, pp. 9–10](https://maths.qmul.ac.uk/~boris/Bonn08.pdf#page=9) · [Author’s bibliography](https://webspace.maths.qmul.ac.uk/b.khoruzhenko/publ.html)

## Exact moments and their application

Take integers \(1\le k\le m\), \(u\ge\lambda_1\), and \(N=k+m+u\). Write \(s_\rho(1^r)\) for the Schur polynomial at \(r\) ones. Let \(x\in(0,1)^k\) have normalized density proportional to \(\Delta(x)^2\prod_i x_i^{m-k}(1-x_i)^u\). On setting \(y_i=x_i/(1-x_i)\), its pushforward has density proportional to \(\Delta(y)^2\prod_i y_i^{m-k}(1+y_i)^{-N}\). The cited evaluations, in these variables, read

\[
\mathbb E s_\mu(x)=\frac{s_\mu(1^k)s_\mu(1^m)}{s_\mu(1^N)},\qquad
\mathbb E s_\lambda(y)=\frac{s_\lambda(1^k)s_\lambda(1^m)}{s_{\lambda'}(1^u)} .
\]

Define \(C_{\lambda\mu}\) by the homogeneous Schur expansion of \(s_\lambda(x_1/(1-x_1),\ldots)\). Combining these *published moment values* with that expansion gives the candidate coefficientwise identity

\[
\sum_{\mu\supseteq\lambda} C_{\lambda\mu}
 \frac{(k)_\mu(m)_\mu}{H_\mu(N)_\mu}
=
 \frac{(k)_\lambda(m)_\lambda}{H_\lambda(N-k-m)_{\lambda'}} .
\]

Here \((z)_\nu=\prod_{(i,j)\in\nu}(z+j-i)\) and \(H_\nu\) is the product of hook lengths. The hook-content formula converts both displayed Schur moment ratios into the displayed content ratios. The coefficientwise assertion is an inference from the source, rather than a quotation of its theorem. For this inference, truncate the substituted polynomial by total degree before taking asymptotic coefficients. With \(k,m\) fixed, the event \(\max x_i\ge1/2\) contributes exponentially little even after the fixed poles of \(s_\lambda(x/(1-x))\): bound the poles by \(\prod_i(1-x_i)^{-\lambda_1}\), then extract an exponential factor from \(\prod_i(1-x_i)^{u-\lambda_1}\). The density normalization grows at most polynomially, by lower-bounding the unnormalized integral on disjoint intervals of length and location proportional to \(1/N\). On \(\max x_i\le1/2\), the Taylor remainder after degree \(D\) is bounded by a constant times \((\sum_i x_i)^{D+1}\). Its expectation is \(O(N^{-D-1})\) by the first moment formula and the finite Schur expansion of this homogeneous polynomial. Thus large-\(N\) coefficients use finitely many moment evaluations, without a positivity assumption on the Schur expansion coefficients. At each order the expressions are polynomials in \(k,m\), so evaluation for every sufficiently large integer pair \(k\le m\) gives the formal two-parameter identity.

## What the sources establish

The beta and beta-prime evaluations and the transpose on the second denominator were publicly available by 2008. They need attribution in any corrected argument. Neither moment formula alone states the content identity posed by Novaes in 2022. The four bounded search queries located no primary paper explicitly formulating this implication as a correction or resolution of Novaes’s question. They do not establish novelty or rule out other derivations. The specific Yeliussizov papers were not assessed. [Novaes, 2022](https://arxiv.org/abs/2209.05963)
