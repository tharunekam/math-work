# A finite cubic-price obstruction from fifteen rational moments

For an infinite ordinary \(B_3\) set with increasing zero-based enumeration \(f\), there are arbitrarily large \(j\) satisfying
\[
100000000 f(j)>155018655(j+1)^3.
\]
In the original Erdős 41 counting notation this gives an unconditional upper bound of \((100000000/155018655)^{1/3}\) on the normalized liminf. A second, independently evaluated integer grid proves the smaller price \(31/20\). These bounds are positive. The zero-liminf conclusion remains open.

## Finite geometric ledger

Write \(A\ge4\), \(B=A-1\), \(r=B/A\), and choose positive integers \(J,M,D\) with \(J>M+A\). Use the finite geometric rank/physical grid and diagonal lower ledger of *RmsGeometricThreshold.md* and *finite-packing/RmsCubicPrice.lean*. Write \(E=4M+6A\). For every integer \(0\le d\le M\), take the least positive integer \(s=s_d\) with \(r^{12s}(1+r^{12d})\le1\). The binomial theorem gives \(r^A\le1/2\), so \(s\le A\). The choices meet \(d+s<J\) and both exponent constraints \(4d+6s,\,2d+6s\le E\). We take \(E\le8J-8\).

Put \(u=r^{4d}\), \(v=r^{2d}\), and \(w=\sqrt{u^2+v^2}\). Choose nonnegative integral coefficients \(x_d=\lfloor\sqrt2Du/w\rfloor\) and \(y_d=\lfloor\sqrt2Dv/w\rfloor\). They satisfy \(x_d^2+y_d^2\le2D^2\) and
\[
x_du+y_dv\ge \sqrt2 D w-(u+v)\ge\sqrt2(D-1)w .
\]
Write \(m_0=1\) and \(m_d=2\) for \(d>0\). Define the real normalized offset signal
\[
Z_0=\sum_{d=0}^M m_d(J-d-s_d)r^{6s_d}(x_du+y_dv).
\]
Multiplication by \(A^E\) recovers the integer offset sum in the finite diagonal ledger. By *GeometricSeparation.sufficient*, together with the charge construction from *RmsCubicPrice.grid*, the grid separates any rational price \(p/q\) strictly below
\[
L=\frac{(1-r^4)^4 Z_0^2}
{D^2\big(8J(1-r^4)+16\big)\big(J(1-r^{12})+2\big)}.
\]
This comparison follows by cancelling \(A^{16+2E}\) from the integer inequality. The primitive and shared-site costs are both included. For any positive integer \(v_0\), take rank dilation \(qv_0\) and physical dilation \(p q^2 v_0^3\). This gives \(q(pq^2v_0^3)=p(qv_0)^3\), the equality required in *ChargedCubicShell.Grid.violation*. Subsequent shells force \(q f(j)>p(j+1)^3\) cofinally, by the same one-based to zero-based transfer as *MovingShellTransfer.cofinal*.

## The offset kernel and its integrated moments

Minimality of \(s_d\) gives
\[
r^{6s_d}\ge\frac{r^6}{\sqrt{1+r^{12d}}}.
\]
For \(t=r^{2d}\), the two radial factors simplify exactly:
\[
\frac{\sqrt{r^{8d}+r^{4d}}}{\sqrt{1+r^{12d}}}
=\frac{t}{\sqrt{1-t^2+t^4}}=:K(t).
\]
The derivative of \(K\) is \((1-t^4)/(1-t^2+t^4)^{3/2}\), hence \(K\) increases on \([0,1]\). Put \(t_d=r^{2d}\). On each interval \([t_{d+1},t_d]\), \(K(t)\le K(t_d)\) and \(1/t\le1/t_{d+1}\). Thus
\[
\int_{t_{d+1}}^{t_d}\frac{dt}{\sqrt{1-t^2+t^4}}
\le K(t_d)\frac{1-r^2}{r^2}.
\]
For \(M=kA\), the omitted interval at zero has length \(t_{M+1}\le2^{-2k}\). On \([0,1]\) the integrand is at most \(2/\sqrt3<2\).

Let \(I\) be its integral from zero to one. For \(y=t^2(1-t^2)\in[0,1/4]\) use the binomial series
\[
(1-y)^{-1/2}=\sum_{i\ge0}4^{-i}\binom{2i}{i}y^i .
\]
All coefficients are positive, and the series converges uniformly here. The \(i\)-th integrated term is
\[
b_i=\frac{((2i-1)!!)^2}{(4i+1)!!},\qquad b_0=1,\quad
\frac{b_{i+1}}{b_i}=\frac{(2i+1)^2}{(4i+3)(4i+5)}.
\]
Indeed, substitution \(u=t^2\) and \(i\) integrations by parts give
\(\int_0^1t^{2i}(1-t^2)^i\,dt=2^ii!/\big[(2i+1)(2i+3)\cdots(4i+1)\big]\).
Set \(I_h=\sum_{i=0}^h b_i\). Positivity gives \(I\ge I_h\), and the displayed ratio is less than \(1/4\), giving the independent upper estimate \(I\le I_h+4b_{h+1}/3\).

Writing \(\Theta=r^2(I_h-2^{1-2k})/(1-r^2)\), the finite Riemann sum bound gives \(\sum_{d=0}^M K(t_d)\ge\Theta\). Including both offset orientations and using \(K(1)=1\), the resulting lower bound is
\[
Z_0^2\ge 2(D-1)^2(J-M-A)^2r^{12}(2\Theta-1)^2
\]
provided \(2\Theta>1\), as holds for both rows below. Every remaining scalar in this calculation is rational. The argument uses only a one-variable integral of a fixed explicit function, with all finite endpoint and coefficient losses retained.

| \(A=D\) | \(J\) | \(k=M/A\) | \(h\) | Certified lower bound on \(L\) |
|---:|---:|---:|---:|---:|
| \(2^{18}\) | \(2^{45}\) | 12 | 6 | 1.550069461915 |
| \(2^{30}\) | \(2^{70}\) | 30 | 15 | 1.550186553418 |

The second row has \(I_{15}=2845510083786574281361952/2638988580586656847123575\). The exact scalar file is *RmsEllipticScalar.lean*. Its audit is confined to the rational arithmetic. The integration and the use of the abstract ledger with these parameter-dependent choices are the paper argument above.

As \(r\uparrow1\), first taking \(D,k,J/(kA)\) sufficiently large, the finite scalar approaches \(4I^2/3\). Thus this moment series also gives two-sided rational approximations to the sharp asymptotic nonproduct pair-charge constant. It does not give coefficients of unbounded size in the cubic-price conclusion.

## Direct discrete replay

The independent program *verify_fixed_rms_price.mjs* uses scaled integer intervals of denominator \(2^{80}\) in place of the integral and square-root estimates. Repeated squaring rounds each endpoint outwards. For a block of offsets \([d,e]\), the certified inequality \(r^{12s}(1+r^{12d})\le1\) covers every offset in the block. The common coefficients are checked against the exact disk \(x^2+y^2\le2D^2\). The smallest lower signal across the block uses \(J-e-s,\ r^{4e+6s},\ r^{2e+6s}\), with the zero offset treated separately. The final positive-integer comparison refers directly to \(L\).

With \(A=4096, J=8388608, M=24576,D=4096\), the 6145 offset blocks give \(L>1.542318625810\). With \(A=262144,J=68719476736,M=2621440,D=131072\), the 655361 blocks give \(L>1.550072088893\). The latter has a margin exceeding 46 parts per million over \(31/20\). Run `node verify_fixed_rms_price.mjs` for the complete integers.
