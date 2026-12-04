# A quantitative B₃ bound from omitted digits

Fix an integer base \(b\ge 2\). For integers \(N\ge1\), let \(P\subseteq\{0,\ldots,N\}\) have unique unordered three-term sums with repetition allowed. Suppose that at \(k\) distinct positions \(0\le j<\lfloor\log_b N\rfloor\), at least one base-\(b\) digit is absent from all elements of \(P\). The missing digit can depend on the position. There exist constants \(C_b,c_b>0\), depending only on the base, for which
\[
 |P|\le C_b N^{1/3}\exp(-c_b k).
\]
In particular, if the number of omitted positions up to \(\log_b N\) is bounded below by a positive multiple of \(\log N\), there is a power saving in the exponent \(1/3\). Infinitely many omitted positions suffice for \(|P|=o(N^{1/3})\) when \(P\) runs through the initial segments of a fixed infinite set satisfying those omissions.

## Proof

Write \(m=|P|\) and assume \(m>0\). Let \(Q\) be the least power of \(b\) exceeding \(3N\), so \(3N<Q\le3bN\). Set \(F(u)=m^{-1}\sum_{a\in P}\exp(2\pi i u a/Q)\) for \(u\in\mathbb Z/Q\mathbb Z\). Each integer has at most six ordered representations as a sum of three elements of \(P\), and such sums lie between 0 and \(3N\). Orthogonality therefore gives
\[
  \sum_{u\bmod Q}|F(u)|^6=\frac{Q}{m^6}\sum_s r_3(s)^2\le\frac{6Q}{m^3}.
\]

Take \(H=2b^2\), and let \(K_H(t)=H^{-1}|\sum_{h=0}^{H-1}\exp(2\pi iht)|^2\). If the omitted digit at position \(j\) is \(d\), then every \(a/b^{j+1}\pmod 1\) for \(a\in P\) lies outside \([d/b,(d+1)/b)\). Its circle distance to \(x_j=(d+1/2)/b\) is at least \(1/(2b)\). At every such point
\[
  K_H(t-x_j)\le \bigl(H\sin^2(\pi/(2b))\bigr)^{-1}\le\tfrac12,
\]
since \(\sin(\pi/(2b))\ge1/b\). Put \(\varepsilon=(8H)^{-5}\) and \(f_j(t)=1+\varepsilon(1-K_H(t-x_j))\). We have \(f_j(a/b^{j+1})\ge1+\varepsilon/2\) on \(P\). The constant Fourier coefficient of \(f_j\) is one. Its other coefficients have magnitude at most \(\varepsilon\) and vanish unless \(0<|h|<H\). Thus its coefficient vector satisfies
\[
  \|\widehat f_j\|_{6/5}\le(1+2H\varepsilon^{6/5})^{5/6}\le 1+\varepsilon/4.
\]

Choose \(D\ge1\) with \(b^D>2H\). Discard positions with \(j+1<D\), and select the most numerous residue class of the remaining positions modulo \(D\). The selected set \(J\) has \(t=|J|\ge(k-D)/D\). Consider the function on \(\mathbb Z/Q\mathbb Z\) given by
\[
 T(a)=\prod_{j\in J}f_j(a/b^{j+1}).
\]
All Fourier terms from multiplying the factors occupy distinct characters. Indeed, two character choices yielding the same frequency would give \(\sum_j (h_j-h'_j)/b^{j+1}\in\mathbb Z\), where \(|h_j|,|h'_j|<H\). For the largest position \(j\) with \(h_j\ne h'_j\), clear \(b^{j+1}\) and reduce modulo \(b^D\). Every other summand and the integer on the right vanish modulo \(b^D\). Hence \(b^D\mid h_j-h'_j\), which contradicts \(0<|h_j-h'_j|<2H<b^D\). All denominators divide \(Q\). Consequently \(\|\widehat T\|_{6/5}=\prod_{j\in J}\|\widehat f_j\|_{6/5}\le(1+\varepsilon/4)^t\), using coefficients for the normalized discrete Fourier transform.

Average \(T\) over \(P\). Its pointwise lower bound and Hölder's inequality give
\[
 (1+\varepsilon/2)^t
 \le \frac{1}{m}\sum_{a\in P}T(a)
 \le \|\widehat T\|_{6/5}\Big(\sum_{u\bmod Q}|F(u)|^6\Big)^{1/6}
 \le(1+\varepsilon/4)^t(6Q/m^3)^{1/6}.
\]
Writing \(\rho=(1+\varepsilon/2)/(1+\varepsilon/4)>1\), we obtain \(m\le(18bN)^{1/3}\rho^{-2t}\). The claim holds with \(c_b=2\log(\rho)/D\) and \(C_b=(18b)^{1/3}\rho^2\).
