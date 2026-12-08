# Fixed-point certificate for all cumulant orders through the 20-square

For every perfect-matching square of side \(1\le k\le20\), every positive integer order \(p\) satisfies
\[
 \frac{(p-1)!}{k^{p-1}}\le\kappa_p(C_{k,k,k})\le\frac{2(p-1)!}{k^{p-1}}.
\]
Rank one is exponential. Rank two has the explicit transform in the [small-square argument](SmallSquareCumulants.md). The script below checks every rank from 3 through 20. It uses the [previous certified single-root disk](../FINITE_SQUARE_ORIGIN.md) and Wästlund’s physical transform recurrence (41). The polynomial reconstruction, the signs at smaller radii, all coefficients and every finite comparison use integers. The proof of how rounding propagates makes the largest finite comparisons practical without representing the exact cumulant numerator at thousands of orders.

## Recovering the numerator and its disk

Use the normalized variable \(u=t/k\). Let \(L=\operatorname{lcm}(1,\ldots,k)\), \(B=L^2\), and \(d=k(k-1)/2\). In row \(i\), store \(L^i B^p\) times the coefficient of \(u^p\) in each live entry of (41). The factors \(L/(k-j)\), \(Bk(i-j+1)/i\), and \(Bk(i-j)/[(k-j)i]\) are integers. The two same-column and previous-column terms of the physical recurrence therefore propagate exactly. Multiplying the final series by every denominator factor gives integers \(C_i=B^i[u^i]P\) following exact division by \(L^k\). The run checks \(P(0)=1\), nonzero coefficient at degree \(d\), and the next two zero coefficients. The degree bound is Wästlund’s Proposition 9.

Write \(q=2k^2\) and \(R=1+1/q\). The earlier origin-disk result proves that the closed disk of radius \(1+1/[k(k-2)]\) contains exactly one zero, which is positive and simple. This radius exceeds \(R\). Exact Horner evaluation gives \(P(R)>0\) for each board checked. Since \(P(0)=1\), its sole possible simple positive zero in the smaller disk cannot be in \([0,R]\). Thus every reciprocal numerator zero \(\beta\) satisfies \(|\beta|<1/R\).

## Certified error for finite powers

Let \(s_p=\sum_\ell\beta_\ell^p\) for \(p\ge1\); write \(P(z)=1+\sum_{i=1}^d c_i z^i\). The exact Newton recurrence is
\[
 s_p + \sum_{i=1}^{\min(d,p-1)}c_i s_{p-i}
       + {\bf1}_{p\le d}\,p c_p=0 .
\]
Choose a power of two \(U\), replace each \(c_i\) by its truncation to multiples of \(1/U\), and truncate the whole convolution sum once at every step. Denote the resulting sequence by \(a_p\). The run checks \(|a_p|\le d+1\) and keeps all comparisons as integer products. Substitution into the exact recurrence produces a residual \(e_p\) with \(|e_p|\le(d+1)^2/U\). This bound includes the single product-sum truncation, at most \(d\) coefficient errors multiplying a bounded \(a_j\), and the term \(p c_p\) only for \(p\le d\).

Up to every computed order, the generating series for \(a_p-s_p\) equals the residual series divided by \(P(z)\). On the unit circle, \(|1/P(z)|\le(1-1/R)^{-d}=(q+1)^d\). Cauchy's estimate bounds every Taylor coefficient of \(1/P\) by the same constant. Thus for every checked \(p\) the error is at most
\[
  p(d+1)^2(q+1)^d/U<1/64 .
\]
This residual estimate controls all earlier errors jointly without a cancellation assumption. For a denominator reciprocal \(0<\alpha\le1\), truncating both its value and its successive powers costs at most \(2p/U\) per power, by induction using that both factors have absolute value at most one in true units. Summing the errors of the denominator powers contributes less than \(1/64\) by the second check on \(U\).

Consequently the computed approximation to \(H_p=k^p\kappa_p/(p-1)!=\sum\alpha^p-s_p\) differs from its true value by less than \(1/32\). For every finite order the script requires both computed distances from the endpoints \(k\) and \(2k\) to exceed \(1/16\). The six-place margin fields in the evidence describe the approximations, rounded down; they are diagnostic only.

## Infinite tail

There are precisely \(2k-1\) unit denominator reciprocals. Every other denominator reciprocal is at most \(1/R\), also checked by integer comparison. If \(e\) is the least integer with \(2^e>2d\), then \((1+1/q)^q\ge2\) by the binomial theorem. For all \(p\ge qe\),
\[
 |H_p-(2k-1)|\le ((k-1)(k-2)/2+d)R^{-p}<2d\,2^{-e}<1 .
\]
Since \(k\ge3\), this yields the required inequalities throughout the infinite tail. At \(k=19\) the finite check covers orders 1–6,497 with 1,658 fractional bits. At \(k=20\) it covers orders 1–7,199 with 1,867 fractional bits. At the latter board the computed distance from the nearer endpoint rounds down to one at the displayed precision, compared with the proved error below \(1/32\).

Run the [BigInt checker](check_square_stable.js) with Node and integer rank arguments. Its [per-board evidence](evidence/square-stable.json) covers sides 3 through 20. The separate [exact power-sum check](FurtherSquareCumulants.md) provides overlapping independent finite comparisons, and the [interpolation/Hurwitz audit](IndependentSquareCumulants.md) reconstructs physical numerator polynomials by a different method.
