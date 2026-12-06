# A uniform capacity comparison outside a small displacement ball

For all \(n\ge3000\), let \(D_{ij}=|i-j|\), and permute its positive distance labels by \(f\), giving \(A\). Define \(\delta_d=f(d)-d,\ L=\sum\delta_d^2,\ q=L/n^2\). If \(q\ge.24\), then
\[
 \log(\operatorname{per} A/\operatorname{per}D)\ \ge\ L/(256n^2).
\]
For smaller \(q\), the same argument controls the exact symmetric scales throughout the interpolation. At every \(n\ge10000\) those scales satisfy \(1.06<nu_i(t)<2.58\), \(nu_0(t)=nu_{n-1}(t)<1.11\), the doubly stochastic matrix has entry maximum \(5.08/n\) and row overlap at least .284.

## Normalize the rows at the natural scale

Let \(h\) be the symmetric natural scale. Use \(m=2.56,\ l=1.075,\ e=1.10,\ D_1=4.14\), so \(l<nh_i<m,\ nh_0=nh_{n-1}<e,\ n^2|\Delta h_i|<D_1\), and natural row overlap exceeds .38. The endpoint follows equally from the certified approximant in natural-profile/small-grid.md, evaluated within half a grid cell of zero; for \(n\ge3000\), linear variation there is \(<4/(2n)\), and the multiplicative error is \(e^{.006}\). Write \(H=\operatorname{diag}(h)\), \(A(t)=D+t(A-D)\) and \(r_i=(H A(t)H{\bf1})_i\).

The nonnegative prefix sums \(P_d=\sum_{k\le d}\delta_k\) have sum \(L/2\) and maximum bounded by \(.656 L^{2/3}\), as proved in prefix-scale-continuation.md. The natural-scale row perturbation is \(t h_i\sum_d\delta_d(h_{i-d}+h_{i+d})\), with zero extension. In summation by parts the surviving first differences contribute in absolute value at most \(mD_1q/n\). Each of the two possible jumps out of the grid contributes with positive sign (the neighbor present at \(d\) and absent at \(d+1\) contributes an endpoint scale times \(P_d\)). Thus
\[
 r_-:=1-mD_1q/n \ \le\ r_i\ \le\
 r_+:=1+mD_1q/n+2me(.656)(q/n)^{2/3}.
\]
In the ranges below \(r_->0\). Before normalizing the rows, the overlap of \(HA(t)H\) is at least
\[
 a=\max\left\{l^2(1-4/n^2)/8,\ .38-2\sqrt2\,m^2\sqrt{q/n}\right\}.
\]
The first bound counts the entries in two parts of a row as in prefix-scale-continuation.md. For the second, each row of the perturbation has absolute sum at most \((m/n)^2\sqrt{2nL}\). The normalized stochastic matrix therefore has row overlap \(B=a/r_+\).

## An explicit scale enclosure

Let \(u\) be the symmetric scaling of \(A(t)\), and put \(v_i=u_i/h_i\). If \(p_i\) is its corresponding row distribution before final scaling (the \(i\)-th row of \(HA(t)H\), divided by \(r_i\)), then \(1=r_i v_i\sum_j p_{ij}v_j\). Apply this equality at the largest and smallest \(v_i\). Subtracting the common mass of the two probability vectors gives for \(X=\max v/\min v,\ R=r_+/r_-\)
\[
 X\le R[1+(1-B)(X-1)] .
\]
Whenever the denominator is positive, put \(X_* = RB/[1-R(1-B)]\). A second application of the original equation at both extrema gives
\[
 (r_+X_*)^{-1/2}\le v_i\le (X_*/r_-)^{1/2}.
\]
The rational checks use upper bounds on square and cube roots and verify every denominator. Larger \(n\) or smaller \(q\) improves the row estimates, increases the overlap lower bound, and decreases the resulting ratio bound.

## Successive capacity bounds

The finite bilinear rearrangement in proofs/global-permanent-mean-square-restriction.md gives \(\log(\operatorname{cap}A/\operatorname{cap}D)\ge (\min_i u_i(1))^2 L\). The van der Waerden bound on the scaling of \(A\) and the natural-profile/large-displacement-3000.md upper bound \(\operatorname{per} S_0<1.29\,n!/n^n\) show that a scale floor \(n\min u_i(1)\ge b\) proves the assertion whenever \(\log1.29<(b^2-1/256)q\). Initially \(q\ge6\) is already covered. Evaluate the scale enclosure at \(n=3000\) in the remaining ranges:

| If \(q\) is at most | Certified floor \(b\) | This proves the gap down to \(q=\) |
| --- | --- | --- |
| 6 | .567 | .81 |
| .81 | .984 | .27 |
| .27 | 1.045 | .24 |

At \(q\le.24,\ n\ge10000\) the same enclosure gives the claimed bounds on all the \(u_i(t)\), using the natural endpoint upper bound separately. Multiply the raw overlap \(a\) by the square of the lower bound on \(v\) to obtain the stated overlap for the exactly scaled matrix. For its largest entry, \(n(HA(t)H)_{ij}\le1.78+m^2\sqrt q\) follows from the natural entry bound and \(\max|\delta|\le\sqrt L\); multiply by \(\max v^2\).

Run `node capacity-displacement-024.js` for the exact constant comparisons.
