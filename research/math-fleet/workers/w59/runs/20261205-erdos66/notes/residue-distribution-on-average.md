# Average distribution in residue classes from mean-square control of sum counts

Let \(A\subseteq\mathbb N_0\) have ordered sum counts \(r(n)\). Assume that for a constant \(a>0\) and all \(X\ge2\),
\[
 \sum_{0\le n<X}|r(n)-a\log(n+1)|^2\ll X\log X. \tag{1}
\]
Fix \(0\le u<v<\infty\). Let \(C_N(B,q)\) count members of \(A\) in \([uN,vN)\) whose residue modulo \(q\) lies in \(B\), and put
\(H_N=2\sqrt{a/\pi}(\sqrt v-\sqrt u)\sqrt{N\log N}\).
For positive integers \(Q=Q(N)\),
\[
\begin{aligned}
 Q=o(\sqrt{\log N})\quad &\Longrightarrow\quad
 \frac1Q\sum_{q\le Q}\max_{j\bmod q}
 \left|\frac{q C_N(\{j\},q)}{H_N}-1\right|\longrightarrow0,\\
 \log(2Q)=o(\log N)\quad &\Longrightarrow\quad
 \frac1Q\sum_{q\le Q}\max_{B\subseteq\mathbb Z/q\mathbb Z}
 \left|\frac{C_N(B,q)}{H_N}-\frac{|B|}{q}\right|\longrightarrow0.
\end{aligned} \tag{2}
\]
The corresponding uniform conclusions over all \(q\le Q\) hold, respectively, when \(Q^3=o(\log N)\) and \(Q=o(\log N)\). Hypothesis (1) allows individual rows to exceed the pointwise square-root error.

## Sampling at reduced fractions

Write \(e(x)=\exp(2\pi i x)\), \(X=1/s\to\infty\), and \(L=\log X\). Set
\[
 F(\alpha)=\sum_{n\in A}e^{-n/X}e(n\alpha),\quad M=F(0),\quad
 E(\alpha)=\sum_{n\ge0}(r(n)-a\log(n+1))e^{-n/X}e(n\alpha),\quad
 G(\alpha)=a\sum_{n\ge0}\log(n+1)e^{-n/X}e(n\alpha).
\]
Then \(F^2=E+G\). Exponential weighting of (1) gives
\[
 \|E\|_2^2\ll XL,\qquad \|E'\|_2^2\ll X^3L, \tag{3}
\]
where the circle has length one. Indeed Parseval reduces the estimates to exponential sums of squared coefficients, with an additional factor \((2\pi n)^2\) for the derivative. Splitting into blocks \([mX,(m+1)X)\), (1) bounds each unweighted block sum by \(O((m+1)X\log((m+1)X+2))\); the exponential tail absorbs all powers of \(m+1\). The same estimate with weight \(e^{-n/X}\) and Cauchy–Schwarz give \(|E(0)|\ll X\sqrt L\). Also \(G(0)\sim aXL\), by a Riemann sum or by splitting off \(\log X\) and summing the integrable logarithmic remainder. Hence \(M^2\sim aXL\).

For \(2\le Q\le\sqrt X\), form the distinct reduced fractions \(b/d\) with \(2\le d\le Q\) and \(1\le b<d\). Their circular distances are at least \(1/Q^2\). Take disjoint arcs \(I_\alpha\) of this length about the fractions. For \(g=|E|^2\), the fundamental theorem of calculus gives
\[
 g(\alpha)\le Q^2\int_{I_\alpha}g+\int_{I_\alpha}|g'|.
\]
Summing and applying (3) yields \(\sum_\alpha |E(\alpha)|^2\le Q^2\|E\|_2^2+2\|E\|_2\|E'\|_2\ll X^2L\).

The nonnegative weights \(\log(n+1)e^{-n/X}\) are unimodal and have maximum \(O(L)\). Partial summation against \(e(n\alpha)\) gives \(|G(\alpha)|\ll L/\|\alpha\|_{\mathbb R/\mathbb Z}\) away from zero. Since \(\sum_{b=1}^{d-1}\|b/d\|_{\mathbb R/\mathbb Z}^{-2}\ll d^2\), their squared contribution over the reduced fractions is \(O(L^2Q^3)\), which is \(O(X^2L)\) for \(Q\le\sqrt X\) and large \(X\). Define
\[
 T_d=\sum_{\substack{1\le b<d\\(b,d)=1}}\left|\frac{F(b/d)}M\right|^4.
\]
Using \(F^2=E+G\) and \(M^4\asymp X^2L^2\) gives
\[
 \sum_{2\le d\le Q} T_d\ll L^{-1}. \tag{4}
\]

## Fourier inversion and averaging over the modulus

Let \(p_j=M^{-1}\sum_{n\in A,\ n\equiv j\bmod q}e^{-n/X}\), and let \(\widehat p(k)=\sum_jp_je(jk/q)=F(k/q)/M\). Write
\[
 C(q)=\max_j|qp_j-1|,
 \qquad V(q)=\max_B\left|\sum_{j\in B}p_j-|B|/q\right|.
\]
Fourier inversion gives \(C(q)\le\sum_{k=1}^{q-1}|\widehat p(k)|\). Since the signed deviations have zero mean, \(V(q)=\frac12\sum_j|p_j-1/q|\), whence \(4V(q)^2\le\sum_{k=1}^{q-1}|\widehat p(k)|^2\) by Cauchy–Schwarz and Parseval.

Every nonzero \(k/q\) reduces to exactly one \(b/d\) with \(d\mid q\); conversely every reduced \(b/d\) with \(d\mid q\), \(d>1\), occurs once. Hölder on each denominator group yields
\[
 C(q)\le\sum_{\substack{d\mid q\\d>1}}d^{3/4}T_d^{1/4},
 \qquad
 4V(q)^2\le\sum_{\substack{d\mid q\\d>1}}d^{1/2}T_d^{1/2}.
\]
Counting the multiples of \(d\) up to \(Q\), another application of Hölder and (4) gives
\[
\begin{aligned}
 \frac1Q\sum_{q\le Q} C(q)
 &\le \sum_{2\le d\le Q}d^{-1/4}T_d^{1/4}
 \le \left(\sum_{d\le Q}d^{-1/3}\right)^{3/4}
       \left(\sum_{2\le d\le Q}T_d\right)^{1/4}
 \ll Q^{1/2}L^{-1/4},\\
 \frac1Q\sum_{q\le Q} V(q)^2
 &\ll \sum_{2\le d\le Q}d^{-1/2}T_d^{1/2}
 \ll \bigl(\log(2Q)/L\bigr)^{1/2}.
\end{aligned}
\]
The mean of \(V(q)\) is bounded by its root mean square. For individual moduli, (4) bounds \(\sum_{k=1}^{q-1}|\widehat p(k)|^4\) by \(O(1/L)\). The preceding inversion and Parseval bounds then give \(C(q)\ll q^{3/4}L^{-1/4}\) and \(V(q)\ll q^{1/4}L^{-1/4}\). When \(Q=1\) the centered quantities vanish identically.

## Removing the exponential weight for mean errors

For each residue class \(j\), assign mass \(q/\sqrt{aN\log N}\) at \(x=n/N\) for each \(n\in A\) in the class. For each subset \(B\), instead assign mass \(1/\sqrt{aN\log N}\) to points from its classes. Call one such positive measure \(\mu\), and set \(\beta=1\) for a single class with the first normalization, or \(\beta=|B|/q\) with the second. Let \(d\nu(x)=dx/\sqrt{\pi x}\) for \(x>0\). For each fixed positive integer \(k\), its Laplace transform equals \(k^{-1/2}\). Taking \(X=N/k\), the preceding estimates and \(M/\sqrt{aN\log N}\to k^{-1/2}\) imply that
\[
 \left|\int e^{-kx}\,d(\mu-\beta\nu)(x)\right|
\]
has mean tending to zero over \(q\le Q(N)\) after taking the appropriate maximum over \(j\) or \(B\). The ranges of (2) ensure \(Q\le\sqrt{N/k}\) eventually. In the uniform ranges the same errors tend uniformly to zero.

For completeness, given \(\epsilon>0\) there exist finite linear combinations \(P_\pm(x)\) of the exponentials \(e^{-kx}\), \(k=1,2,\ldots\), satisfying \(P_-\le 1_{[u,v)}\le P_+\) for \(x\ge0\) and \(\int(P_+-P_-)\,d\nu<\epsilon\). To see this, set \(y=e^{-x}\). The function \(y^{-1}1_{[u,v)}(-\log y)\) is bounded, is zero near \(y=0\), and is continuous apart from the two interval endpoints. It admits continuous envelopes from above and below whose integral gap is arbitrarily small for the finite measure obtained by pushing \(e^{-x}d\nu\) onto \([0,1]\), since this measure has no endpoint atoms. Approximate each envelope uniformly by a polynomial and shift it by its approximation error in the appropriate direction. Multiplication by \(y\) gives the required \(P_\pm\).

For either type of \(\mu\), positivity and \(0\le\beta\le1\) now bound \(|\mu([u,v))-\beta\nu([u,v))|\) by \(\epsilon\) plus a fixed finite linear combination, with nonnegative coefficients, of the absolute Laplace errors above. Taking maxima and means and then sending \(\epsilon\) to zero proves (2), since \(\nu([u,v))=2(\sqrt v-\sqrt u)/\sqrt\pi\). The same argument with maxima alone proves the uniform assertions.
