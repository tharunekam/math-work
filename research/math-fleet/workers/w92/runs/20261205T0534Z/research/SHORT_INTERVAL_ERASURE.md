# Sparse floor partners and short-interval estimates

For Erdős 470(ii), let \(M=2^{k+1}-1\), \(p=M+u\), and \(M^{3/5}\le u\le M^{4/5}\), with \(k,u\) positive integers. In the R2 criterion the abundance is \(A=M(p+1)-uq\). Let \(C\) be the union over **all** these \(k,u\) of the positive integers \(q\) satisfying \(0<A<q\) and \(q=\lfloor jp/u\rfloor\) for some integer \(j\). Allowing composite \(p\), arbitrary parity, and exact quotients enlarges the set of actual R2 candidates.

**Counting lemma.** For every sufficiently large \(X\) and every interval \(J\subseteq[X,2X]\) of length \(1\le L\le X\),
\[
 |C\cap J|\ll (\log X)(1+LX^{-1/6}).
\]
The implied constant is absolute.

**Proof.** The abundance inequalities give the open interval
\[
 I_u=\left(M+\frac{M^2}{u+1},\ M+\frac{M(M+1)}{u}\right).
\]
If \(I_u\) meets \([X,2X]\), the prescribed range of \(u\) gives \(M^{6/5}\ll X\ll M^{7/5}\). In particular \(M\ll X^{5/6}\), so \(M\le X/2\) for sufficiently large \(X\). The endpoints then give \(u\asymp U=M^2/X\). Write \(T=M/U=X/M\gg X^{1/6}\). For this fixed \(M\), all relevant windows have length
\[
 \frac{M^2}{u(u+1)}+\frac{M}{u}\asymp T^2 .
\]
Their left endpoints decrease with \(u\), and consecutive left endpoints differ by \(M^2/((u+1)(u+2))\asymp T^2\) throughout the relevant range. Thus \(J\) meets \(O(1+L/T^2)\) windows, allowing overlap. Within one window consecutive floors \(\lfloor jp/u\rfloor\) are at least \(\lfloor p/u\rfloor\gg T\) apart. If \(L\le T^2\), the bounded number of intersecting windows contributes \(O(1+L/T)\) points. If \(L>T^2\), each contributes \(O(T)\) and their number is \(O(L/T^2)\). Summing over the \(O(\log X)\) possible exponents \(k\) proves the bound.

**Consequence for prime estimates.** Put \(w(n)=\Lambda(n)\mathbf1_{n\notin C}\), where \(\Lambda\) is the von Mangoldt function. For any complex test \(F\) with \(|F|\le1\), the triangle inequality gives
\[
 \left|\sum_{n\in J}(\Lambda(n)-w(n))F(n)\right|
 \ll (\log X)^2(1+LX^{-1/6}).
\]
For every fixed \(\varepsilon,A_0>0\), this is \(o(L/(\log X)^{A_0})\) uniformly for \(X^\varepsilon\le L\le X\). The same \(w\) works at every dyadic scale and vanishes on every candidate \(q\) in the stated denominator range. In particular, any estimate for bounded tests with an allowed absolute error \(O(L/(\log X)^{A_0})\) carries over at that precision to \(w\), including for frequencies chosen depending on \(p,k\). Averaging these marginal estimates with nonnegative normalized weights preserves the same comparison after normalizing each sum by its interval length. This leaves open arguments that use correlations of the errors, the arithmetic structure of the true primes, or a larger denominator range.

For scale comparison, Matomäki–Shao–Tao–Teräväinen obtain \(\Lambda-\Lambda^\sharp\) discorrelation from nilsequences with arbitrary logarithmic savings in every interval of length \(H\ge X^{5/8+\varepsilon}\) in their stated range. Matomäki–Radziwiłł–Shao–Tao–Teräväinen give the corresponding conclusion in almost all intervals for \(H\ge X^{1/3+\varepsilon}\). Guth–Maynard give the ordinary prime-count asymptotic for intervals with length exponent strictly above \(17/30\). These results specify different tests and ranges. The counting lemma describes the information lost when only their marginal estimates at the displayed precision are retained. [All intervals](https://arxiv.org/abs/2204.03754) · [Almost all intervals](https://arxiv.org/abs/2411.05770) · [Short-interval prime count](https://annals.math.princeton.edu/2026/203-2/p06)

This ordinary mathematical argument identifies a limitation of one proof strategy. The existence of a genuine prime \(q\) for unbounded \(k\) and the original infinitude theorem remain open in W92.
