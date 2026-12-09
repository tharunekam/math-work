# Sharp Poisson errors for the actual tilted death count

Let the price be real, \(-1<u<1\), and retain the uniform regime \(\lambda=k^2/m\le A\sqrt{k}\), \(m\ge n\ge k\), of the [marked crossover and TV theorem](../tilted-death-count-crossover.md). Write \(D\) for the physical tilted number of deaths, \(G(h)=\mathbb E h^D\), \(\mu=\lambda r_k\), and \(\nu=\mathbb E D\). For sufficiently large \(k\), uniformly over these boards and prices, one has
\[
 d_{\rm TV}(D,\operatorname{Poi}(\mu))\le C_A(1+\mu)^{-1/2},
 \qquad d_{\rm TV}(D,\operatorname{Poi}(\nu))\le C_A(1+\nu)^{-1}.
\]
These rates describe growing means; the linked theorem separately gives convergence for bounded means. The powers displayed here cannot be improved uniformly. The improvement at the actual mean comes from cancellation of the first derivative of the normalized probability generating function.

**Analytic estimate.** For \(\mu\ge1\) put \(B(z)=G(z)e^{-\mu(z-1)}\). The marked crossover gives a uniform bound on \(|z|\le2\), hence on each fixed number of derivatives on \(|z|\le1\). Let \(P_r\) be its Taylor polynomial of fixed degree \(r\) about 1, \(R=B-P_r\), and \(a_j=[z^j]e^{\mu(z-1)}R(z)\). Taylor's formula on the straight segment from 1 to \(z=e^{it}\) gives \(|R(z)|\le C_r|t|^{r+1}\) and \(|R'(z)|\le C_r|t|^r\) for \(-\pi\le t\le\pi\). The constants may depend on \(A\). Parseval applied to the series and to \((z\partial_z-\mu)\) times the series yields
\[
 \sum_j |a_j|^2\le C_r\mu^{-r-3/2},
 \qquad
 \sum_j (j-\mu)^2|a_j|^2\le C_r\mu^{-r-1/2}.
\]
Indeed \(1-\cos t\ge 2t^2/\pi^2\), and after removal of the exponential the differentiated remainder is \(\mu(z-1)R+zR'\), bounded by \(C_r(\mu|t|^{r+2}+|t|^r)\). The Gaussian integrals give the exponents shown. As \(\sum_{j\ge0}(1+(j-\mu)^2/\mu)^{-1}\le C\sqrt{\mu}\) by comparison to its integral on either side of the nearest integer, weighted Cauchy–Schwarz gives
\[
  \sum_{j\ge0}|a_j|\le C_{A,r}\mu^{-(r+1)/2}.
\]
This also proves an expansion to each fixed order in the signed coefficients of \((z-1)^l e^{\mu(z-1)}\); no probability is assigned to these corrections separately.

Since \(B(1)=1\), use \(r=0\) for the first bound. Since \(B'(1)=\nu-\mu\) stays bounded, replacing \(\mu\) with \(\nu\) leaves all uniform compact analytic bounds intact. At that choice the first derivative is exactly zero. Use \(r=1\) to obtain the second bound. Values of the chosen center below 1 are covered by enlarging the constant.

**Sharp constants along a crossover.** Recall \(q_k=\lambda^2(U_{k,2}-r_k^2)/(2k)\). Along any sequence with \(\mu\to\infty\) and \(q_k\to q\ne0\), the marked transform gives \(\nu-\mu\to 2q\), \(\operatorname{Var}D-\nu\to 2q\). Then
\[
 \sqrt{\mu}\,d_{\rm TV}(D,\operatorname{Poi}(\mu))\longrightarrow |q|\sqrt{2/\pi},
 \qquad
 \nu\,d_{\rm TV}(D,\operatorname{Poi}(\nu))\longrightarrow 2|q|\,(2\pi)^{-1/2}e^{-1/2}.
\]
For the first limit retain the linear coefficient \(\nu-\mu\), with signed remainder \(O(\mu^{-1})\). The absolute sum of the coefficients of \((z-1)e^{\mu(z-1)}\) equals \(\mathbb E|J-\mu|/\mu\) for \(J\sim\operatorname{Poi}(\mu)\). For the second limit retain the quadratic coefficient \((\operatorname{Var}D-\nu)/2\), with signed remainder \(O(\nu^{-3/2})\). The corresponding absolute sum is \(\mathbb E|(J-\nu)^2-J|/\nu^2\) for \(J\sim\operatorname{Poi}(\nu)\). The standardized Poisson converges to a standard normal \(N\), and its uniformly bounded fourth moments justify the two absolute-moment limits. Use \(\mathbb E|N|=\sqrt{2/\pi}\), \(\mathbb E|N^2-1|=4(2\pi)^{-1/2}e^{-1/2}\), and the factor \(1/2\) in total variation. For instance \(n=k,\ m=\lceil k^{3/2}\rceil,\ u=1/2\) gives \(q=-4/45\) by the independently derived saturated profile, realizing both lower orders. This is ordinary analysis of the matching queue; it does not assert the unrestricted complex zero-free conjecture.
