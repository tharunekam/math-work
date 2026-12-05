# Necessary odd-part and degree conditions from the local differential equation

Let \(b=1+2^Lr\) be a fixed odd integer with \(r\) odd. Put \(s=2^L\), \(k=\mathbb F_{2^n}\), \(g=\gcd(n,L)\), \(h=2^g\), and \(d=\gcd(r,2^n-1)\). Let \(c_0\in\mathbb F_2\) be the constant from the local form \(H(X)=(Z^s+Z+c_0)^r\) of \(H=X^b+(X+1)^b\) at infinity. It equals one for \(L>1\). Write \(\operatorname{Tr}\) for the relative trace \(k\to\mathbb F_h\).

For every \(\beta\in k\), the derivative cover admits a geometrically integral component of the ordered sheet cover with at least
\[
h\,N(\beta),\qquad N(\beta)=\#\{\lambda\in\mu_d:\operatorname{Tr}(\lambda\beta)=\operatorname{Tr}(c_0)\},
\]
simultaneously specified distinct input roots, defined over \(k\). In particular if \(hN(\beta)\ge6\) for some \(\beta\), the monomial has differential uniformity at least six over \(k\) whenever
\[
2^{n/2}\ge 2(b-3)^2(2(b-3)-3)+23.
\]

For an eligible permutation exponent \(b\) at even \(n\), the previous [valuation obstruction](POSITIVE-VALUATION-OBSTRUCTION.md) also forces \(g=2\) if \(\Delta=4\), once \(2^{n/2}\ge32((b-1)/2)^6\). Combining the two criteria, beyond both thresholds a necessary condition for \(\Delta=4\) is
\[
\gcd(n,L)=2,\qquad
\begin{cases}
\gcd(r,2^n-1)=1& 4\mid n,\\
\gcd(r,2^n-1)\in\{1,3\}& n\equiv2\pmod4 .
\end{cases}
\]
The condition on the odd part applies to parameters that vary with \(n\) whenever both displayed numerical thresholds hold for the actual pair.

## Construction of the simultaneous sheets

Use the Hahn series field \(k((u^{\mathbb Q}))\), whose elements have well-ordered rational-exponent support. Its only elements algebraic over \(k\) are in \(k\): any algebraic constant must satisfy \(v^{Q}=v\) for some power \(Q\) of \(|k|\). A nonzero such \(v\) has valuation zero and subtracting its coefficient of \(u^0\) would otherwise produce a solution of positive valuation. Put \(\theta=u^{-1}+\beta\), \(t=\theta^r\).

For each \(\lambda\in\mu_d\) the explicitly defined Hahn series
\[
A_\lambda=\sum_{j\ge1} \lambda^{1/s^j}u^{-1/s^j}
\]
has well-ordered support and coefficients in the perfect field \(k\). It satisfies \(A_\lambda^s+A_\lambda=\lambda u^{-1}\). The map \(v\mapsto v^s+v\) on \(k\) has kernel \(\mathbb F_h\) and image \(\ker(\operatorname{Tr})\): its image lies in this kernel and both sides have size \(|k|/h\). Thus \(A_\lambda+v\) supplies \(h\) distinct solutions of \(Z^s+Z=\lambda\theta+c_0\) over the series field precisely for the indicated trace condition on \(\lambda\). Solutions from distinct labels have different \(\lambda\theta\). Each \(Z\) has negative valuation, so the inverse to the [local coordinate](INTEGER-FULL-FIBRES.md) converges at \(Z\), producing a distinct input \(X\) with \(H(X)=t\). The coordinate coefficients are binary, so all the roots belong to this same Hahn field.

The field generated over \(k(t)\) by any tuple of these roots is finite, separable and has constant field \(k\). It is therefore the function field of a geometrically integral component of the ordered-tuple cover defined over \(k\). For at least six sheets, choose one from each of three distinct translation pairs; translation has orbits of size two and leaves \(H\) unchanged. The corresponding tuple component lies in the residual triple complete intersection and avoids all pair-coincidence graphs generically. Its genus is at most \(1+T^2(2T-3)\) for \(T=b-3\), by the product-of-three-lines calculation in [the fixed integer critical-value proof](POSITIVE-INTEGER-CRITICAL-VALUES.md). At most \(21T^2\) normalized points are deleted. Hasse–Weil gives the asserted effective threshold over this very field \(k\).

## Evaluation when the fixed group has order four

If \(g=2\), then \(L\) is even, \(c_0=1\) and \(h=4\). When \(4\mid n\) the trace of one vanishes, so \(\beta=0\) makes every label admissible. If \(d>1\), then \(d\ge3\) and at least twelve sheets result.

When \(n\equiv2\bmod4\) one has \(\operatorname{Tr}(1)=1\). If \(d>3\), take \(1,\lambda\in\mu_d\) with \(\lambda\notin\mathbb F_4\). The two linear trace functionals \(\beta\mapsto\operatorname{Tr}(\beta)\) and \(\beta\mapsto\operatorname{Tr}(\lambda\beta)\) are independent over \(\mathbb F_4\) by nondegeneracy of the finite-field trace pairing. Thus some \(\beta\) gives value one for both, supplying eight sheets. This leaves precisely the displayed divisibility restriction, since \(d\) is odd.
