# Angular variation near zeros of midpoint fields

Let \(C\) be a \(C^1\) field of real symmetric cubics on an open set in \(\mathbb R^n\), satisfying JD Jones's fourth midpoint equation \(Q_C(DC)=0\). Give the finite-dimensional tensor spaces Euclidean norms and measure all first derivatives using Hilbert–Schmidt norms. On the set \(C\ne0\) put \(g=\|C\|\), \(A=C/g\), and write \(H=\|DA\|\). Extend the measurable nonnegative function \(H\) by zero on the zero set.

**Results.** In every dimension there is a constant \(K_n\) such that
\[
 |\nabla\log g|\le K_n H \qquad(g>0).
\]
At every boundary point of the zero set the local integral of \(H^n\) diverges. For \(n\ge2\), if \(H\) is locally in weak \(L^n\), a zero adjacent to nonzero values has at most finite vanishing order. In particular a smooth field satisfying both the fourth and sixth midpoint equations, on a connected open domain with this weak \(L^n\) bound, is either everywhere nonzero or identically zero. The last conclusion uses the separately proved infinite-flatness theorem for the paired equations. The amplitude estimate and energy bound apply to the fourth equation alone.

These deductions are W100 additions to the midpoint analysis. They apply across changes of support rank and do not require a continuous choice of projective direction at a zero.

## The amplitude differential

For any unit cubic \(B\) and any nonzero covector \(\xi\), the real rank-one result in *RankOneSymbol.md* gives \(Q_B(\xi\otimes B)\ne0\). Indeed vanishing would place the value cubic \(B\) entirely on its radical, where it is already zero in each slot. The product of the unit cubic sphere and unit covector sphere is compact. Continuity and homogeneity therefore give
\[
 \|Q_B(\xi\otimes B)\|\ge c_n|\xi|,\qquad
 \|Q_B(J)\|\le M_n\|J\|
\]
with \(c_n>0\) and \(M_n<\infty\) uniform over unit \(B\). The product rule gives \(DC=dg\otimes A+g\,DA\). Since the equation is linear in both its value and derivative arguments,
\[
 Q_A(d\log g\otimes A)=-Q_A(DA),
\]
which proves the asserted estimate with \(K_n=M_n/c_n\).

## A solid-angle estimate

Fix a zero \(p\) having nonzero values in every neighborhood. Inside any prescribed sufficiently small ball centered at \(p\), choose \(q\) with \(g(q)>0\), set \(R=|q-p|\), and choose a spherical cap \(\Gamma\subset S^{n-1}\) of positive surface measure and \(m>0\) such that \(g(p+R\omega)\ge m\) for \(\omega\in\Gamma\). Suppose \(g(p+x)\le L_j|x|^j\) for small \(x\). The case \(j=1\) follows from \(C^1\) regularity and \(C(p)=0\).

For small \(r>0\) set \(u_r(x)=\log\max(g(x),L_j r^j)\). Its radial restriction is Lipschitz, finite even on intervening zeros, and has derivative bounded almost everywhere by \(K_n H\) in radial coordinates. At threshold equality the derivative is zero almost everywhere on that level set by one-dimensional absolute continuity. Thus for every direction in the cap for which the integral is finite,
\[
 \log\frac{m}{L_jr^j}\le K_n\int_r^R H(p+s\omega)\,ds .
\]
The same inequality holds trivially for an infinite right-hand side. Hölder's inequality with radial weight \(s^{n-1}\), followed by integration over the cap, gives
\[
 \int_{r<|x-p|<R} H(x)^n\,dx
 \ge \frac{|\Gamma|}{K_n^n}\,
 \frac{\log^n(m/(L_j r^j))}{\log^{n-1}(R/r)}.
\]
For \(n=1\) use the unweighted ray integral directly. Taking \(j=1\) proves divergence at every boundary zero. If the field vanishes to infinite order, take \(j\) successively through all positive integers. The cap, \(m\), \(K_n\) and \(R\) are independent of \(j\), so the integral divided by \(\log(R/r)\) tends to infinity.

## Weak critical control and finite vanishing order

Assume \(n\ge2\), and define
\[
 W=\sup_{\lambda>0}\lambda\,|\{x\in B_R(p):H(x)>\lambda\}|^{1/n}.
\]
For each measurable \(D\subset B_R(p)\), integration of the distribution bound gives
\(\int_D H\,dx\le \frac{n}{n-1}W |D|^{1-1/n}\).
On a dyadic annulus \(s<|x-p|<2s\), integration over the cap of the radial first-power integral is at most \(s^{1-n}\int_D H\,dx\le c_n' W\). Summing the geometric shells and using the preceding radial estimate gives
\[
 |\Gamma|\log\frac m{L_j r^j}\le K_n c_n' W\bigl(1+\log_2(R/r)\bigr).
\]
Consequently \(j\le K_n c_n'W/(|\Gamma|\log 2)\). In particular an infinitely flat zero cannot be on the boundary of the nonzero set. For the smooth paired midpoint equations the W100 proof in *ZeroValueFlatness.md* shows that every zero is infinitely flat. Under local weak \(L^n\) control the zero set is therefore both open and closed on the connected domain, giving the result. In one dimension constant-field rigidity already follows from the real rank-one theorem.

[Real symbol theorem](RankOneSymbol.md) · [Paired-jet flatness at zeros](../ZeroValueFlatness.md)

## Definable normalized fields

The dyadic proof uses only the bound
\(\int_{B_s(p)}H\,dx\le M s^{n-1}\) for small \(s\). In particular it applies when the normalized field \(A\) on \(\{C\ne0\}\) is locally definable in any o-minimal expansion of the ordered real field. Each scalar component of \(A\) has absolute value at most one. Restrict a component to a line parallel to a coordinate axis. The positive and negative signs of its directional derivative on \(\{C\ne0\}\) form definable families of subsets of these lines. By cell decomposition each fiber has uniformly boundedly many interval components, including across different parallel lines. On each sign interval the integral of the absolute derivative over any subinterval is at most two, by monotonicity and boundedness. The derivative is zero at its remaining zero-sign points, so the total integral along a line intersected with a ball is uniformly bounded. Fubini over the transverse \((n-1)\)-ball then gives the displayed \(M s^{n-1}\) estimate after summing over the finitely many components and coordinate directions.

Consequently a \(C^1\) quartic field of locally definable normalized direction can have only finite contact order at a zero on the boundary of its nonzero set. A smooth field satisfying the paired fourth and sixth equations and these local definability hypotheses is globally zero on its connected domain as soon as it takes the zero value. No restriction to polynomially bounded structures is needed. The amplitude itself need not be definable.

The uniform component bound follows from cell decomposition, as in van den Dries, *Tame Topology and O-minimal Structures*, chapter 3.
