# One-sided Fourier bounds for Bose–Chowla windows

For each prime power \(b>2\), put \(M=b^2-1\). There is an explicit cyclic Sidon set of \(b\) marks such that, for every \(0<L<M\), one of its translated windows gives an integer Sidon set in \([1,L]\) of size at least
\[
\left\lceil \frac{bL}{M}+
 \frac{\sqrt b\,\sin(\pi L/M)}{M\sin(\pi/M)}\right\rceil .
\tag{1}
\]
This holds for every affine copy of the cyclic construction. Let \(h(L)\) be the maximum size of an integer Sidon set in \([1,L]\). The same lower bound therefore holds for \(h(L)\).

## Construction and its complete spectrum

Let \(E=\mathbb F_{b^2}\), \(F=\mathbb F_b\), take a generator \(g\) of \(E^\times\), and choose \(\theta\in E\setminus F\). Define \(S=\{\log_g(\theta+x):x\in F\}\) in \(\mathbb Z/M\). If two products of the shifted elements are equal, cancellation of the common \(\theta^2\) coefficient and linear independence of \(1,\theta\) over \(F\) give equality of both sums and products of the two base-field inputs. Hence the unordered input pairs agree, including repeated entries. Thus \(S\) is Sidon. [Bose and Chowla, *Theorems in the additive theory of numbers*](https://repository.ias.ac.in/8578/)

Let \(H=(b+1)\mathbb Z/M\), the logarithms of \(F^\times\). No difference of distinct marks belongs to \(H\). Indeed \((\theta+x)/(\theta+y)=c\in F^\times\) implies \((1-c)\theta=cy-x\), forcing \(c=1\) and \(x=y\). The \(b(b-1)\) distinct ordered nonzero differences therefore exhaust \(G\setminus H\), where \(G=\mathbb Z/M\). This identity is preserved by translation and by every unit multiplier, since \(H\) is the unique subgroup of its order.

Use \(\widehat f(j)=\sum_{s\in G} f(s)\exp(-2\pi i js/M)\). Then \(\widehat{1_S}(0)=b\), and summing the ordered differences gives for \(0<j<M\)
\[
|\widehat{1_S}(j)|^2=b-\sum_{d\in H}\exp(-2\pi i jd/M)
=\begin{cases}1&(b-1)\mid j,\\ b&(b-1)\nmid j.\end{cases}
\tag{2}
\]
In particular the frequency \(j=1\) has magnitude \(\sqrt b\) for \(b>2\). For \(b=2\) this frequency has magnitude \(1\).

## A nonnegative function bounds its nontrivial Fourier coefficient

For \(I_K=\{0,\ldots,K-1\}\) and \(0<K<M\) put \(Y_s=|S\cap(s+I_K)|\), \(\mu=bK/M\). The magnitude of its nontrivial Fourier coefficient is \(|\widehat{1_S}(j)\widehat{1_{I_K}}(j)|\), by finite convolution. Write \(y=\min_sY_s\), \(z=\max_sY_s\). Both \(Y-y\) and \(z-Y\) are nonnegative. Each has first Fourier coefficient of magnitude \(|\widehat Y(1)|\), while the sum of a nonnegative function dominates the magnitude of every Fourier coefficient. The geometric-series identity gives
\[
\min(\mu-y,z-\mu)\ \ge\
 \frac{\sqrt b\,\sin(\pi K/M)}{M\sin(\pi/M)}
 \ \ge\ \frac{2\sqrt b\,\min(K,M-K)}{\pi M}.
\tag{3}
\]
The last inequality uses \(\sin(\pi t)\ge2\min(t,1-t)\) on \([0,1]\) and \(\sin(\pi/M)\le \pi/M\). A maximizing window can be rotated and lifted into \([1,K]\). Its integer positive differences are distinct, since their residues are distinct. This proves (1).

For \(K=rb\) and \(1\le r\le (b-1)/2\), take \(a=b-r-1\). The complementary length is \(L=M-K=(a+1)b-1\). Its maximum occupancy is \(b-y\), and \(\mu=r+r/M\). As \(K\le M/2\), (3) gives
\[
h(L)\ \ge\ b-r+
 \left\lceil\frac{2\sqrt b\,rb}{\pi M}-\frac{r}{M}\right\rceil .
\tag{4}
\]
If \(r\ge2\sqrt b\), the gain before rounding is greater than \(4/\pi-1/[2(b+1)]>1\) for \(b\ge3\), using \(\pi<22/7\). Therefore \(h((a+1)b-1)\ge a+3\) throughout this range, witnessed by the same Bose family. More precisely, if \(r=o(b)\) then the first expression in (3) is \((1+o(1))r/\sqrt b\), by \(\sin t/t\to1\). Taking \(r=\lceil b^{51/100}\rceil\) along unbounded prime powers gives a growing gain with \(r=o(b)\). No condition in this statement asserts that \(a\) is prime, a prime power, or the prime power immediately preceding \(b\).

## Exact variance and a separate pointwise upper bound

Write \(K=(b+1)d+u\), \(0\le u\le b\). Among positions in \(I_K\), \(u\) residue classes modulo \(b+1\) have \(d+1\) representatives and the others have \(d\). If \(n_c\) are these counts, then \(\sum_c n_c^2=K^2/(b+1)+u(b+1-u)/(b+1)\). In \(\sum_sY_s^2\), equal positions contribute \(bK\). Each ordered pair of different position classes contributes one by the relative difference identity. Consequently
\[
\operatorname{Var}(Y)
 =\frac{bK+K^2-\sum_c n_c^2}{M}-\mu^2
 =\mu(1-K/M)-\frac{u(b+1-u)}{M(b+1)}.
\tag{5}
\]
For \(K=rb\), \(2\le r\le b/2\), we have \(1-K/M\ge1/3\), \(\mu\ge r\), and the subtracted term is at most \((b+1)/(4M)\le1/4\). Thus \(\operatorname{Var}(Y)\ge r/6\).

For any \(1\le j<M\), \(|\widehat{1_{I_K}}(j)|\le M/(2\min(j,M-j))\). Using (2), Fourier inversion and pairing the frequencies gives
\[
|Y_s-\mu|\le U:=\sqrt b\,H_{\lfloor M/2\rfloor}
\le\sqrt b(1+\log M),
\tag{6}
\]
where \(H_n=\sum_{j=1}^n1/j\) and \(\log\) is natural. Averaging \((z-Y_s)(Y_s-y)\ge0\) gives \(\operatorname{Var}(Y)\le(z-\mu)(\mu-y)\). Hence \(\mu-y\ge \operatorname{Var}(Y)/U\). In the stated range this proves at least \(r/(6\sqrt b(1+\log M))\). The sharper one-sided inequality (3) bypasses the logarithm. It proves no corresponding logarithm-free pointwise upper bound on \(|Y_s-\mu|\).

## A shorter-window bound on the maximum discrepancy

Write \(k=\min(K,M-K)\). Complementation of the window changes the sign of its deviation from the mean and shifts its starting point, so it suffices to bound length \(k\le M/2\). For
\[
1\le d\le\lfloor(k+1)/2\rfloor,\qquad A_\pm=k\pm(d-1),
\]
both \(A_\pm\ge d\) and \(A_++d-1\le2k\le M\). A suitable translate of \(d^{-1}1_{I_{A_+}}*1_{I_d}\) majorizes \(1_{I_k}\), since its trapezoidal plateau has length \(A_+-d+1=k\). The analogous convolution with \(A_-\) minorizes \(1_{I_k}\), since its support has length \(A_-+d-1=k\) and its values are at most \(1\).

For either convolution, (2) bounds the nonconstant Fourier contribution to its count against \(S\) by
\[
\frac{2\sqrt b}{M}\sum_{j=1}^{\infty}\min\{A_\pm,M/(2j)\}\min\{1,M/(2dj)\}
\le\sqrt b\bigl(2+\log(A_\pm/d)\bigr).
\]
For the inequality, bound the decreasing summand by its integral over \([0,\infty)\). The three ranges cut at \(M/(2A_\pm)\) and \(M/(2d)\) contribute \(1,\log(A_\pm/d),1\), after multiplication by \(2/M\). The two means differ from \(bk/M\) by \(b(d-1)/M\). Hence the absolute discrepancy is at most
\[
\frac{b(d-1)}{M}+\sqrt b\bigl(2+\log((k+d-1)/d)\bigr).
\]
Taking \(d=\min(\lfloor(k+1)/2\rfloor,\lfloor M/\sqrt b\rfloor)\), one has \(b(d-1)/M\le\sqrt b\) and \(k/d\le\max(2,2k\sqrt b/M)\), since \(\lfloor M/\sqrt b\rfloor\ge M/(2\sqrt b)\). In particular
\[
\max_s|Y_s-\mu|\le\sqrt b\left(3+\log(3+2k\sqrt b/M)\right).
\tag{7}
\]
The pointwise bound is \(O(\sqrt b)\) throughout \(k=O(b^{3/2})\), with a constant depending only on the constant in that length bound. A logarithm remains at lengths proportional to \(M\).

## Scope and exact checks

The oscillation in (1) improves lower bounds from the actual modular construction on either side of its mean. Its guaranteed gain near \(K=rb=o(M)\) has order \(r/\sqrt b\). This is smaller than the order-\(r\) gain needed to interpolate the near-square lower bound with subpolynomial error when the prime-power gap has polynomial size.

The companion Python script constructs the finite fields and tests each listed set's complete ordered-difference histogram. It checks (5) with integer denominators cleared and the variance bound, both one-sided rational consequences of (3) using \(2/\pi>7/11\), the elementary two-strip correction, and the integer midpoint implication. All lengths and all unit multipliers are included for \(b\le11\) among the listed examples. Larger examples use the specified representative multipliers and lengths. Every tested length uses all cyclic translations. The ordinary proof above establishes the uniform statements.
