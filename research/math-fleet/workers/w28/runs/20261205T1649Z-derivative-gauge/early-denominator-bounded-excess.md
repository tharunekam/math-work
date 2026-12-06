# Bounded early denominator excess in each prime-exponent window

Fix a nonattained reduced rational \(x=A/D\in(0,1)\). Assume its ordinary totient-ratio CDF has derivative \(d\in(0,\infty)\) at \(x\). Let \(H\to\infty\), \(m=\prod_{p\le H}p^{B_p}\) with independent \(\Pr(B_p=1)=1/p\), and condition on \(E_H=\{H(R_m-x)\in I\}\), where \(R_m=\varphi(m)/m\) and \(I\) is any fixed bounded interval of positive length bounded away from zero. Either sign is allowed. Put
\[
 Z_H(u)=\frac1{\log H}\sum_{\substack{p\mid m\\p\le H^u}}\log p,\qquad
 W_H(u)=\min(Z_H(u),1),\qquad 0<u\le1 .
\]

**Floor.** Uniformly on each compact interval in \((0,1]\), \(W_H(u)\ge u-o_{\Pr}(1)\) under this conditional law. Indeed \(\Pr(E_H)\sim d|I|/H\). The ordinary factorial tail gives \(\omega(m)\le C\log H/\log\log H\) with conditional probability \(1-o(1)\) for any fixed \(C>1\): with \(r\) at this cutoff and \(S=\sum_{p\le H}1/p=O(\log\log H)\), the ordinary tail is at most \((eS/r)^r\le H^{-C+o(1)}\). For \(m_0=\prod_{p\mid m,p\le Q}p\), the product inequality \(1-\prod(1-t_i)\le\sum t_i\) gives
\[
 (D m_0)^{-1}\le |R_{m_0}-x|\le O_I(H^{-1})+\omega(m)/Q .
\]
The first inequality is rational separation and uses nonattainment. Thus \(m_0\gg_{x,I}Q/(1+\omega(m))\) simultaneously for \(2\le Q\le H\). The floor itself also holds without the derivative assumption: the known [all-power window lower bound](all-power-cutoff-window-mass.md) still gives \(\Pr(E_H)\gg H^{-1}(\log H)^{-C'}\), sufficient for the same rank truncation.

**Pointwise strict excess.** For every fixed \(u\in(0,1)\), choose a fixed narrow \(B=[c,b]\subset(0,u)\), \(b/c<1.1\). Let \(K=K(c,b)\) be a valid [high-sector cutoff](high-factorial-all-cutoff-tangents.md) of the form \(m_0(c,b)+\lceil 2/c\rceil\). Put \(p_B=\Pr(\mathrm{Pois}(\log(b/c))\ge K)>0\). Then
\[
 \liminf_{H\to\infty}\mathbb E[W_H(u)\mid E_H]\ge u+(1-u)p_B .
\]
The high-sector law transfers to the linear prefix, including all individual probabilities for counts \(N_B\ge K\). Impose the independent void on \((H,H^3]\) in the full law, of probability tending to \(1/3\). Its joint probability on each detected sector tends to that same factor times the sector probability under the full local conditioning. The tail beyond \(H^3\) exceeds \(\epsilon/H\) with unconditional probability \(o(H^{-1})\). Contract and enlarge \(I\), divide by the void probability and use the linear-prefix tangent. On \(N_B\ge K\), \(Z_H(u)\ge Kc\ge2\). On its complement use the uniform floor.

**Integrated strict excess.** Fix \(0<a<b<1,\ b/a<1.1\). Let \(N\) count marks in \([a,b]\), \(K=K(a,b)\) as above, \(P\sim\mathrm{Pois}(\log(b/a))\), and \(p=\Pr(P\ge K)\). Then
\[
 \liminf_{H\to\infty}\int_a^b\{\mathbb E[W_H(u)\mid E_H]-u\}\,du
 \ \ge\ { (b-a)^2\over2}
 \left\{{1-p\over K}+\mathbb E\left[{\boldsymbol 1_{P\ge K}\over 1+P}\right]\right\}.
\]
Indeed \(W_H\) is constant between successive marks. On a gap of length \(\ell\) within \([a,b]\), apply the uniform floor just before its upper endpoint to see an integrated excess of at least \(\ell^2/2-\ell o_{\Pr}(1)\). There are at most \(N+1\) gaps. Cauchy's inequality gives \(\sum\ell^2\ge(b-a)^2/(N+1)\). All functions being averaged in this step are bounded, including on the exceptional rank event. On \(N<K\) use \(1/(N+1)\ge1/K\); the remaining sector is exactly identified by the marked-void transfer. The formula need not be sharp, but is strictly positive in every fixed exponent window of this kind.

The ordinary unconditional mean of \(Z_H(u)\) tends to \(u\) by \(\sum_{p\le y}(\log p)/p\sim\log y\). In particular, an ordinary conditional upper estimate for this bounded first moment on even one of the displayed windows would rule out the putative rational derivative. No such upper estimate is proved here.