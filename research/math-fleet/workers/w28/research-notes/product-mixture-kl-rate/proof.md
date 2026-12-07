# KL cost at each fixed product-mixture exponent

Write \(Y=1/h,\ H=\log Y,\ c=30/43\). Suppose the Euler log distribution has a finite strictly positive ordinary derivative at \(y\). Write \(Q_Y\) for the law of the independent-prime prefix through \(Y\), conditioned on the **full** log Euler product lying in \(y+hI\) for a fixed bounded interval \(I\) of positive length. Under the original measure the log Euler product is the sum of \(B_p\log(p/(p-1))\), with independent Bernoulli bits of success probability \(1/p\).

For any mixture \(M_Y\) of \(K_Y\) product laws on these bits, if \(\limsup\log K_Y/H\le\kappa<\infty\), then
\[
 \liminf_{Y\to\infty}{D(Q_Y\Vert M_Y)\over H}
 \ \ge\ {\mathbb E}\!\left[
 {\boldsymbol1_{\{N\ge2\}}\over N-1}(T-\kappa)_+\right]>0.
\]
The integrand is defined as zero for \(N<2\). Here the points \(u_i\) form a Poisson process with intensity \(du/u\) on \((c,1)\), \(N\) is their number, and \(T=\sum(1-u_i)-\max_i(1-u_i)\) when there are at least two. Consequently, approximation with \(D=o(H)\) requires \(\log K_Y/H\to\infty\). The implication holds along subsequences as well.

## Removing the finite-count assumption

Let \(\lambda_Y\) be the mixing weights in any given countable representation and put \(\kappa_j=\limsup H_{1-1/j}(\lambda_Y)/H\) for \(j\ge2\), permitting infinity. The same lower bound holds with \(\kappa_N\) in the integrand. Here \(H_s(\lambda)=(1-s)^{-1}\log\sum\lambda_i^s\). Finite support of size \(K\) gives \(H_s\le\log K\).

For completeness, use the physical fractional-affinity bound in the worker's December 7 commit 44c2df8a7d00923ab5ec38142ffe31468207e031, with the full/finite window identification in 896af4dc14af253ccfde61751773fd15936ba237. Partition the upper band in finitely many disjoint bins. For each pattern with one mark in each of \(j\ge2\) selected bins and none elsewhere in the band, restrict to the good omitted-tail event as in that proof. Let \(q(z)\) be the resulting **subprobability** on the prefix, \(\pi=\sum q\). For any product probability \(P\) the cited dependence on \(P\) is uniform:
\[
 \sum_z q(z)^{1/j}P(z)^{1-1/j}
 \le C_{\rm mesh,j}\exp[-H(T_{\rm box}-O_j({\rm mesh}))/j],
\]
where \(T_{\rm box}\) uses any representative exponent per occupied bin. At fixed partition and rank the constants are independent of \(Y\). Subadditivity of the concave power \(1-1/j\) followed by summation over components multiplies this upper bound by at most \(\sum_i\lambda_i^{1-1/j}=\exp(H_{1-1/j}/j)\). Dividing the affinity by \(\pi^{1/j}\) normalizes the subprobability. Jensen applied to the log-likelihood ratio, equivalently monotonicity from Rényi divergence of order \(1/j\) to KL divergence, gives
\[
 D(q/\pi\Vert M_Y)\ \ge\
 {H(T_{\rm box}-O_j({\rm mesh}))-H_{1-1/j}(\lambda_Y)+\log\pi-O_{\rm mesh,j}(1)\over j-1}.
\]
Use the maximum with zero, and omit zero-mass boxes. The good patterns, together with one residual category, form a finite disjoint latent classification. It may depend on coordinates beyond the prefix. The KL chain rule gives \(D(Q_Y\Vert M_Y)\ge\sum_a\pi_aD(Q_{Y|a}\Vert M_Y)-H(a)\). The finite entropy and the sum of the \(\pi\log\pi\) corrections are \(O(1)\) for a fixed partition. Now take the lower limit, use the established conditional Poisson limit and good-tail bound, refine the mesh with bounded rank, then increase the rank bound. The Poisson process is simple and the bin boundaries have zero intensity. The integrands are nonnegative. This yields the formula. An infinite rank-specific limsup contributes zero at that rank. No uniformity in the rank or mesh was used.

## Explicit positive coefficient at every finite exponent

The same argument may retain only the subband \((c,b)\), \(c<b<1\), and leave all other primes in the complement. On the event of \(j\) points in \((c,b)\), ignore the points outside that interval by applying the partition proof to that subband alone. Its probability is \((c/b)(\log(b/c))^j/j!\), its retained \(T\) is at least \((j-1)(1-b)\), and its physical denominator is \(j-1\). Thus for any integer \(j\ge2\) the KL lower coefficient is at least
\[
 {c\over b}{(\log(b/c))^j\over j!}
 \left(1-b-{\kappa\over j-1}\right)_+.
\]
For example, take \(b=4/5\) and \(j>1+5\kappa\). The coefficient is strictly positive. The supplied replay replaces \(\log(b/c)\) by the lower bound \(1-c/b\) and uses only rational arithmetic. For exponents \(1/4,1,2,4,10\) it certifies lower coefficients at least \(10^{-5},10^{-11},10^{-19},10^{-38},10^{-100}\), respectively. These values give lower bounds on the KL rate and have no bearing on the existence of the assumed derivative.

## A small-Shannon-entropy converse for KL rates

The Rényi entropies in this lower bound cannot all be replaced by the Shannon entropy in a purported positive KL-rate obstruction. In fact there is a mixture with mixing Shannon entropy tending to **zero** and \(D(Q_Y\Vert M_Y)\le 3\log H\).

Let \(\mu\) be the ordinary product-prefix law. The hit has probability of order \(1/Y\), so \(D(Q_Y\Vert\mu)\le H+O(1)\) by conditioning and data processing. Put \(\tau=(\log H)/H\) for sufficiently large \(Y\). For \(L=-\log\mu\), independence gives
\[
 \log{\mathbb E}_\mu e^{\tau L}
 =\sum_{p\le Y}\log[(1-1/p)^{1-\tau}+p^{\tau-1}]
 \le\sum_{p\le Y}p^{\tau-1}=O(H).
\]
Indeed \(p^\tau\le1+(H-1)\log p/H\) by convexity on the interval of log-prime sizes. One has \(\sum_{p\le Y}1/p\le1+H\) by the harmonic bound, and \(\sum_{p\le Y}(\log p)/p\le 2H\) because \(\lfloor m/p\rfloor\ge m/(2p)\) for \(m=\lfloor Y\rfloor\) and \(\sum_{p\le m}\lfloor m/p\rfloor\log p\le\log(m!)\le mH\). By the entropy inequality,
\[
 H(Q_Y)\le{\mathbb E}_{Q_Y}L
 \le [D(Q_Y\Vert\mu)+\log{\mathbb E}_\mu e^{\tau L}]/\tau
 =O(H^2/\log H).
\]
Take \(\varepsilon=H^{-3}\) and \(M_Y=(1-\varepsilon)\mu+\varepsilon Q_Y\), expanding \(Q_Y\) into its exact singleton product components. These mixing weights have Shannon entropy \(h_2(\varepsilon)+\varepsilon H(Q_Y)=o(1)\). Pointwise \(M_Y\ge\varepsilon Q_Y\) gives the claimed KL upper bound. This construction explains why the earlier Shannon lower bound requires total-variation convergence and why count or order-sensitive mixing bounds can still force a positive KL rate. The cash problem itself remains open.

Run `node verify.cjs` for the complete rational witnesses for the displayed finite-exponent numerical bounds.
