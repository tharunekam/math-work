# Amplitude closure and finite refinement

Suppose \(K\) satisfies the exact all-center dual midpoint condition. Whether the same condition follows for every scalar multiple \(\alpha K\) is open here. The supplied sixth-order formula gives an exact necessary test for this proposed closure. At a point write \(C=K(x)\), \(B=DK(x)\), and let \(T_C B\) be the part of the sixth coefficient with three \(C\) factors and one \(B\). All the other sixth-order terms are quadratic in the field and its derivatives. Hence
\[
 F_6(\alpha K)=\alpha^2(\alpha^2-1)T_CB
\]
at every point of an exact solution. Midpoint invariance for one additional amplitude \(\alpha\notin\{0,1,-1\}\) consequently implies \(T_C B=0\). Together with the quartic condition, this is exactly the frozen affine linearized hypothesis used in [the polynomial proof](polynomial-rigidity.md). All nonzero tensor critical values then have zero first variation, in the precise sense \((D_wC)(e,e,e)=0\) whenever \(K(e,e)=\lambda e\) with \(\lambda\ne0\).

Linear interpolation of midpoint maps does not preserve the geodesic subdivision identity, even on constant solutions. In dimension one with constant \(K=c\ne0\), endpoints \(o-h,o+h\) have positive midpoint \(o+c^{-1}\log\cosh(ch)\). The interpolation with its negative-sign counterpart producing amplitude \(\alpha\) gives \(o+\alpha c^{-1}\log\cosh(ch)\). The actual positive midpoint for \(\alpha c\) is \(o+(\alpha c)^{-1}\log\cosh(\alpha ch)\), with a different fourth-order coefficient for \(\alpha\notin\{0,1,-1\}\).

## Arbitrarily deep finite dyadic checks can miss a failure at a second amplitude

For every \(N\ge1\) there is a smooth one-dimensional Euclidean coefficient \(k\) for which both signs at amplitude one have arithmetic midpoints on every interval in the \(2^{-N}\) grid on \([0,1]\) whose arithmetic midpoint is also on the grid. At amplitude two the two midpoints of \([0,1]\) both lie strictly to the right of \(1/2\).

To see this, write \(k=H'\). The local one-dimensional affine coordinates for the positive and negative connections at amplitude \(\alpha\) have respective derivatives \(\exp(\alpha H)\) and \(\exp(-\alpha H)\). A geodesic midpoint is therefore the median of the relevant positive density restricted to its interval. The original coordinate interval can be rescaled arbitrarily small if desired.

Fix a nonzero smooth nonnegative bump \(\phi\) compactly supported in \((0,1)\), and let
\[
 I(A)=\int_0^1(\cosh(A\phi(t))-1)\,dt.
\]
In each cell of the grid, place two disjoint compressed copies of \(\phi\) with opposite signs and the same width. On cells left of \(1/2\) use amplitude \(A>0\) and width \(l>0\). On cells right of \(1/2\) use amplitude \(B>A\) and width \(l I(A)/I(B)\). Choose \(l\) small enough that the two bumps fit in the cell. Their signed sum defines \(H\) in the cell, extended by zero away from the bumps, and all cells join smoothly.

For amplitude one each cell has the same \(\exp(H)\) and \(\exp(-H)\) masses, namely its length plus \(2lI(A)\). Every interval whose endpoints and arithmetic midpoint are grid points therefore has that midpoint as median for both signs.

At amplitude two the excess mass in a left cell is \(2lI(2A)\) and that in a right cell is \(2lI(A)I(2B)/I(B)\), the same for both signs. The ratio \(I(2u)/I(u)\) is strictly increasing for \(u>0\). Indeed the positive Taylor series \(I(u)=\sum_{j\ge1}c_j u^{2j}\), with every \(c_j>0\), makes this ratio the weighted average of \(4^j\) with probabilities proportional to \(c_j u^{2j}\). Its derivative with respect to \(\log u\) is the strictly positive covariance of \(4^j\) with \(2j\). The total right half therefore has strictly greater mass than the left one for both signs at amplitude two. Both medians lie to the right of \(1/2\), as claimed.

This example concerns any prescribed finite grid. Its coefficient does not have exact complementarity for every sufficiently small interval at every center: the one-dimensional rigidity theorem forbids that. The construction does not refute full all-center amplitude closure. It shows exactly why checking only a prescribed finite dyadic tree cannot prove it.
