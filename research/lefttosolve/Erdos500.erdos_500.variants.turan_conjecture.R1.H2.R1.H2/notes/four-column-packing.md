# Four-column obstruction and quantitative packing

The new Lean modules are awaiting kernel verification.

## Shattering threshold

The direct graph argument excludes every shattered set of four columns. Its neighborhood VC dimension bound is therefore three. The parameter passed to uniform_parameters is the forbidden shattering size.

| Quantity | Current packing specialization | Four-column specialization |
| --- | --- | --- |
| Forbidden shattering size | 252 | 4 |
| Sauer bound on \(q\) sampled columns | \(\sum_{i=0}^{251}\binom qi\) | \(1+q+\binom q2+\binom q3\) |
| Row count in the existing generic constructor | \(q^{253}\) | \(q^5\) |

For the new threshold, the exact Sauer bound is
\[
S(q)=1+q+\binom q2+\binom q3=\frac{q^3+5q+6}{6}.
\]
The integer choice
\[
m=S(q)+1=\frac{q^3+5q+12}{6}
\]
satisfies the strict Sauer inequality and, for \(q\ge2\), satisfies \(m\le q^3\).

## An explicit uniform sample size

Let \(0<\rho\le1\), and define positive integers
\[
B=\lceil1/\rho\rceil,\qquad
L=\lceil\log_2 B\rceil+4,\qquad
q=16BL.
\]
Then \(L\ge4\), \(q\ge64\), \(B\le2^{L-4}\), and \(L^2\le2^L\).

Bernoulli's inequality gives
\[
(1-1/B)^B\le\tfrac12.
\]
For \(B=1\) the left side is zero. For \(B>1\), apply Bernoulli to
\[
\left(1+\frac1{B-1}\right)^B
\ge1+\frac B{B-1}>2
\]
and invert. Since \(\rho\ge1/B\), it follows that
\[
(1-\rho)^q\le2^{-16L}.
\]

These choices also give
\[
q^6=2^{24}B^6L^6\le2^{9L},\qquad
q^{10}=2^{40}B^{10}L^{10}\le2^{15L}.
\]
Consequently the existing generic row choice \(m=q^5\) obeys
\[
m^2(1-\rho)^q\le2^{-L}<\tfrac12.
\]
The exact Sauer choice \(m=S(q)+1\le q^3\) obeys the stronger bound
\[
m^2(1-\rho)^q\le2^{-7L}<\tfrac12.
\]

For every integer \(n>0\) and \(d\le n\) with \(\rho n\le d\), the same parameters therefore satisfy
\[
2m^2(n-d)^q<n^q.
\]
This is the exact finite half-probability hypothesis used by uniform_half_parameters and joint_half_density. The sampled columns may repeat.

## Link-cover density

After the four-column obstruction is propagated through the packing bridge, the existing witness count and normalization give
\[
\frac{|P|}{n}\le
\frac{2\delta(m+q+1)^4}{\rho^m},
\]
where \(P\) is the set of pivots whose links have no cover with fewer than \(m\) centers and fewer than \(d=\lceil\rho n\rceil\) uncovered rows.

Thus, for any \(\tau>0\), the choice
\[
\delta_{\mathrm{cover}}
=\frac{\tau\rho^m}{2(m+q+1)^4}
\]
ensures \(|P|\le\tau n\). This uses the same normalization from a bound of \(\delta_{\mathrm{cover}}\binom n4\) on one-edge four-sets in a tetrahedron-free uniform host.

With the exact Sauer row count,
\[
q=O\!\left(\rho^{-1}\log(1/\rho)\right),\qquad
m=O\!\left(\rho^{-3}\log^3(1/\rho)\right).
\]
For \(0<\tau\le1\), the exact identity
\[
\log\frac1{\delta_{\mathrm{cover}}}
=m\log\frac1\rho+4\log(m+q+1)+\log\frac2\tau
\]
yields
\[
\log\frac1{\delta_{\mathrm{cover}}}
=O\!\left(\rho^{-3}\log^4(1/\rho)+\log(1/\tau)\right)
\quad\text{as }\rho\downarrow0.
\]

For \(0<\varepsilon\le1\), an admissible choice of landmark sample sizes is
\[
\gamma=\frac{\varepsilon}{256},\qquad
k=\left\lceil\frac{256}{\varepsilon}\log\frac{128}{\varepsilon}\right\rceil,\qquad
l=\lceil32/\varepsilon\rceil+1.
\]
The elementary inequality \(1-x\le e^{-x}\) gives
\((1-\gamma)^k\le\varepsilon/128<\varepsilon/64\), as required.
Set
\[
\rho=\frac{\varepsilon}{32(3k+l+1)},\qquad
\tau=\frac1{8(k+l+1)},\qquad
\delta_{\mathrm{approx}}
=\min\left(\delta_{\mathrm{cover}},\frac{\varepsilon}{8192(k+1)}\right).
\]
Then \(k+l=O(\varepsilon^{-1}\log(1/\varepsilon))\),
\(\rho^{-1}=O(\varepsilon^{-2}\log(1/\varepsilon))\), and
\(\tau^{-1}=O(\varepsilon^{-1}\log(1/\varepsilon))\).
At the landmark approximation stage this yields
\[
\log(1/\delta_{\mathrm{approx}})
=O\!\left(\varepsilon^{-6}\log^7(1/\varepsilon)\right)
\quad\text{as }\varepsilon\downarrow0.
\]

Integration requires checker receipts for the four-column modules and a packing bridge using threshold four. The exact cubic Sauer choice also requires its explicit arithmetic parameter lemma.
