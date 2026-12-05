# A finite ten-lag bound for Singer spacings

Let \(D\) be a cyclic perfect difference set with \(k\) points in \(\mathbb Z/M\), \(M=k(k-1)+1\). If \(M/k\ge10^7\), its largest cyclic spacing satisfies
\[
G(D)>(1.5+10^{-4})M/k .
\]
A spacing includes the occupied endpoint. This proof is finite and characteristic-independent. Its use of local pair correlations and positive trigonometric sums is motivated by the work of Altman and Chase. [Altman and Chase, *On the smallest gap in a sequence with Poisson pair correlations*](https://arxiv.org/abs/2210.17466)

Normalize distances by \(k/M\), so the \(k\) spacings have mean one. Set \(\delta=1/10000\) and assume each normalized spacing is at most \(3/2+\delta\). Choose a starting mark uniformly from the cycle and let \(X_i\) be the \(i\)-th successive spacing after that mark. These random variables have a stationary joint law. Put \(S_j=X_1+\cdots+X_j\), and let \(U\) be independent uniform noise on \([-\eta,\eta]\), where \(\eta=k/(2M)\le H=1/20000000\). Write \(Y_j=S_j+U\), \(\mu_j=\operatorname{law}(Y_j)\), \(\nu_j=\sum_{s=1}^j\mu_s\).

Use \(1\le j\le9<k\). Every directed cyclic difference is unique. The atoms of all the raw lag laws are distinct integer multiples of \(2\eta\), each of mass \(1/k\), since an ordered pair determines its initial mark and its lag. All \(S_j\) are strictly less than the normalized period \(k\). Thus smoothing gives \(\nu_j\) a density at most \(1/(2\eta k)=M/k^2\le1\). Also \(Y_j\ge(2j-1)\eta>0\), \(\mathbb E Y_j=j\), and \(Y_1\le3/2+\delta+H\).

## Transport from the interval model

Set \(e=\delta+H,\ a=1/2+e,\ b=3/2+e,\ c=7/12\). Write \(F_\rho\) for the cumulative distribution function of a finite measure \(\rho\), and let \(P\) be the uniform probability on \([a,b]\). Because \(\mu_1\) has density at most one and support bounded above by \(b\), \(D=F_{\mu_1}-F_P\) is nonnegative everywhere. Its integral is \(e\), the difference of the two means. On \([a,b]\) it is nonincreasing. Define
\[
\alpha=\mathbb E(1/2-Y_1)_+ .
\]
The integral of \(D\) on \((-\infty,1/2]\) is \(\alpha\). The area on \([a,c]\) is at least \((c-a)D(c)\), so \(0\le\alpha\le e\) and \(D(c)\le(e-\alpha)/(c-a)\).

Let \(\lambda_j\) be Lebesgue measure restricted to \([1/2,j+1/2]\). Its mass and first moment agree with those of \(\nu_j\). Denote their unnormalized one-dimensional Wasserstein distance by \(W_j=\int|F_{\nu_j}-F_{\lambda_j}|\); set \(W_0=0\). Since \(F_P\le F_{\lambda_1}\), the integral of \((F_{\mu_1}-F_{\lambda_1})_+\) is at most \(e\), giving \(W_1\le2e\).

For \(s\ge2\) write \(D_i=(1/2-X_i)_+\). Convexity and independent centered noise give \(\mathbb E D_i\le\alpha\) by Jensen and stationarity. Pointwise,
\[
Y_s\ge s/2-H-\sum_{i=1}^{s}D_i.
\]
With \(A=s/2-H>c>0\), it follows that
\[
\Pr(Y_s\le c)\le\frac{s\alpha}{A-c},\qquad
\mathbb E(c-Y_s)_+\le\frac{c\,s\alpha}{A}.
\]
For the second inequality, use \(Y_s\ge0\) and \((c-y)_+\le(c/A)(A-y)_+\) for \(y\ge0\).

The difference \(F_{\nu_j}-F_{\lambda_j}\) is nonincreasing on \([1/2,j+1/2]\), and is nonpositive beyond that interval. The integral of its positive part up to \(c\) is at most \(e+\sum_{s=2}^j\mathbb E(c-Y_s)_+\), since \(F_{\lambda_1}=F_{\lambda_j}\) there. At \(c\) its value is at most \(D(c)-e+\sum_{s=2}^j\Pr(Y_s\le c)\), because \(F_P(c)-F_{\lambda_1}(c)=-e\). This upper bound after inserting the displayed estimates is nonnegative: it is affine in \(\alpha\), and at \(\alpha=0\) and \(\alpha=e\) this follows from \(c-a<1\) and \(2/(1-H-c)>1\), respectively. Thus its positive area above \(c\) is bounded by this upper bound times \(b_j=j+1/2-c\). The two CDFs have equal first moments, so the integral of the absolute difference is twice the integral of its positive part. For \(j\ge2\),
\[
W_j\le 2\left[
 e+b_j\left(\frac{e-\alpha}{c-a}-e\right)
 +\alpha\sum_{s=2}^{j}
 \left(\frac{cs}{s/2-H}+\frac{b_js}{s/2-c-H}\right)
\right].\tag{1}
\]
The parameter \(\alpha\) is common to all \(j\). Every nonnegative linear combination of the right sides therefore has its maximum at \(\alpha=0\) or \(\alpha=e\).

## Centered Fourier Gram bound

Take ten points \(T_i=S_i\), \(0\le i<10\), with \(S_0=0\); weights \(w=(2,5,7,8,9,9,8,7,5,2)\); and \(t=8\pi/3\). Define \(A_j=\sum_{i=0}^{9-j}w_iw_{i+j}\) and \(A_{10}=0\). The exact values \(A_0,\ldots,A_9\) are \(446,427,378,312,238,165,102,53,20,4\). Nonnegativity of the expected squared modulus of \(\sum_iw_i\exp(it(T_i-i))\) gives
\[
0\le A_0+2\operatorname{Re}\sum_{j=1}^9 A_j e^{-itj}\mathbb E e^{itS_j}.
\]
The smoothed coefficients \(\mathbb E e^{itY_j}\) equal \(\sin(t\eta)/(t\eta)\) times the raw coefficients. This multiplier is in \([0,1]\); hence the inequality remains valid with all off-diagonal coefficients smoothed.

In the comparison model \(\mu_j^\circ=\lambda_j-\lambda_{j-1}\), the distribution is uniform on \([j-1/2,j+1/2]\); set \(\lambda_0=0\). Its centered Fourier coefficient is \(2\sin(t/2)/t=-\sqrt3/t\). With \(\Delta_j=\widehat\nu_j(t)-\widehat\lambda_j(t)\), \(|\Delta_j|\le tW_j\) by the \(t\)-Lipschitz property of \(e^{itx}\) and one-dimensional transport. The model error at lag \(j\) is \(\Delta_j-\Delta_{j-1}\). Summation by parts and \(\cos t=-1/2\) give the PSD upper bound
\[
A_0-\frac{2\sqrt3}{t}\sum_{j=1}^9 A_j
 +2t\sum_{j=1}^9\sqrt{A_j^2+A_jA_{j+1}+A_{j+1}^2}\,W_j.\tag{2}
\]
Use \(t\le176/21\) from \(\pi<22/7\), \(\sqrt3>433/250\), and round the nine coefficient square roots upward to hundredths by integer square-root arithmetic. Substituting (1) and taking the maximum of the two endpoint sums bounds (2) above by \(-6.0890\ldots<0\), a contradiction. This proves the stated finite bound. The exact rational program also verifies a nine-point uniform-weight alternative with \(\delta=1/14000,t=3\pi\), for which the upper bound is \(-0.1034\ldots\). [Exact-rational program](verify_singer_lag_constants.py) · [Exact numerical receipts](singer-lag-constants-replay.json)

For Singer sets \(k=r+1,M=r^2+r+1\), deleting \(G(D)-1\) consecutive empty sites leaves an integer Sidon set of \(r+1\) marks in at most \(M-G(D)+1\) sites. This supplies an effective linear saving in the classical Singer crop for every prime power \(r\) with \(M/k\ge10^7\). It concerns \(r+1\) marks; the separate universal prime-power-mark-count fifth-site theorem remains open beyond the verified finite range.
