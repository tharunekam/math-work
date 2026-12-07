# Polynomial stationary growth at every fixed gap

Let \(K=2^A<Q=K+g<2K\) be the terminal orders of a nonconstant positive affine family accountable to @kamijyojapan's registered odd-cardinality question. Denote the stationary counts at the smaller and larger terminals by \(t,v\). Both are even and \(g\) is even. Write \(a=d_D-1,\ b=d_E-1\) for the original orders \(d_D,d_E\) of the two stationary moments, so \(\{a,b\}=\{0,2\}\). Put \(N=\max(2,t+a,v+b)\). Then
\[
       K\le(4N)^{g+2}.
\]
Thus for every fixed \(g\), **both stationary counts grow at least as a positive constant times \(K^{1/(g+2)}\)** for increasing \(K\). Uniformly in \(g\), both counts grow at least as a positive constant times \(\log K/\log\log K\).

For a finite stationary set \(S\) of \(m\) exponents write \(P_S=\prod_{i\in S}2^i\) and \(W_d(S)=(d)_m P_S A_d(S)\). The positive normalized sum \(A_d\) is at least one and less than \(e\), since the complement expansion is bounded by \(\prod_{i\in S}(1+2^{-i})<e\). Take the quotient of the constant and top equations in [StationarySupportDecision.md](StationarySupportDecision.md). With \(V=\nu_2((g-1)!)\), the top odd multiplier is exactly \((K)_g/(K\,2^V)\). Cancelling gives
\[
  e^{-2} < K\,2^V\,\frac{a!}{b!}\,
     \frac{(v+b)!}{(t+a)!}\,
     \frac{(K+t-1)!}{(K+g+v-1)!} < e^2 .
\]
This is an estimate for one rational number at the actual integer counts. The parity of \(r=t-v\) excludes the unmatched exponent \(r=g-1\).

If \(r\ge g\), the last quotient has \(r-g\) factors at least \(K\); the stationary factorial quotient is at least \(N^{-(r+2)}\). Thus \(K^{r-g+1}<2e^2 N^{r+2}\); since \((r+2)/(r-g+1)\le g+2\), \(K<2e^2N^{g+2}\). If \(r\le g-2\), the last quotient is at most \(K^{r-g}\) and the middle quotient is at most \(N^{\max(0,2-r)}\). Thus \(K^{g-r-1}<2^{g+1}e^2 N^{\max(0,2-r)}\). Now \(\max(0,2-r)/(g-r-1)\le2\), so \(K<2^{g+1}e^2N^2\). Both results imply the displayed uniform bound for \(N\ge2,\ g\ge2\).

The earlier [stationary mass estimate](StationaryMassAndGap.md) gives \(t\ge(1-1/A)(g-1)\) for \(A\ge4\), so \(g\le1+4t/3\). The cardinality inequalities \(c\le2b_0+5,\ b_0\le2c-1\), with \(c,b_0\) the ordinary and exceptional stationary sizes, make both comparable to \(N\) up to absolute additive constants. Taking logarithms gives the stated uniform growth. When \(g=2\) and the smaller terminal is ordinary, \(a=0,b=2\). In the branch \(r\ge2\), the factor \(N^{r+2}\) above can then be replaced by \(N^{r-2}\); if \(r=2\) the resulting inequality bounds \(K\) absolutely, while \(r\ge4\) gives \(N\gg K\). In the other branch \(N\gg\sqrt K\) follows directly. In particular the smaller-ordinary gap-two orientation always has \(N\gg\sqrt K\).

These estimates concern the two stationary sets in an affine family. [The count comparison for \(K=64\)](Order64Exceptional.md) applies extra finite information to one of these two orientations.
