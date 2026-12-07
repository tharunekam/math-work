# Mixed covers with all positive atom weights at least \(61t/250\)

For any finite weighted bipartite tournament and any family of path triples meeting every directed square, if every positive weight in both parts is at least \(61t/250\), then \(t^3-(t-L)_+^3\le3D_t+8M\). The weights are arbitrary real numbers, and both cardinalities are unrestricted. No stationarity or common lattice is needed.

Normalize \(t=1\), delete zero weights, and write \(\delta=61/250,\ K=8\delta,\ \gamma=K/2-K^2/12\). If both part masses are at most one, use the Jensen estimate in SHARP_ONE_TYPE_BLOCK.md. Otherwise interchange the parts as needed so that \(B\ge1\). Put \(s_0=\min_{A}p_a\) (an empty part gives an acyclic orientation), and price ABB faces by \(c_a=8\min(1,s_0/U_a)\), with \(c_a=8\) if \(U_a=0\). For every selected AAB path \(u\to b\to v\), replace it by the ABB path through \(v\) for each possible completion. Completing mass is at most \(U_v\), so the new priced cost is at most \(8\) times the old face's weight. The resulting pure cover costs at most \(8M\). Sort the B intervals by priced outgoing mass as in ATOM_THRESHOLD.md.

For an A row let \(s\) be its flagged mass in the first unit of B, \(j\) its inversion area inside this prefix, and \(x\) its unflagged mass outside the prefix. Its ordinary outgoing mass is \(U=1-s+x\), its full inversion area \(J\ge j+sx\), and \(I=\int_{\rm flagged}(1-u)\,du=j+s^2/2\). In every row,
\[
 3(1-U)_+^2+c_aJ \ge K I+\gamma s^2.
\]
When \(x\le s\), we have \(U\le1,\ c_a\ge K\). After subtracting \(K I+\gamma s^2\), the remaining lower bound is \(3(x-(1-K/6)s)^2\). When \(x\ge s,\ c_a\ge K\), the contribution beyond \(KI\) is at least \(Ks^2/2\). In the remaining case \(c_a<K,\ U>1,\ c_aU=8s_0\ge K\). The coefficient of \(j\) in the difference is nonpositive. Substitution of the upper bound \(j\le s(1-s)\) gives at least \(s(c_a U-K)+Ks^2/2\) beyond \(KI\). This proves the row inequality.

Let \(\ell_i\) be the lengths of the consecutive vertex intervals in the unit prefix, with midpoint \(m_i\), and let \(V_i\) be the actual outgoing A mass there. All lengths except possibly the last are at least \(\delta\). Each row has \(s^2\ge\sum_{i\,{\rm flagged}}\ell_i^2\). After weighting the row inequalities by \(p_a\), each cell has a price \(z_i=K(1-m_i)+\gamma\ell_i\) multiplying its B mass \(V_i\). Its own deficit gives
\[
  3D_1+8M\ge \sum_i\ell_i(z_i-z_i^2/12).
\]
Indeed \(3(1-V_i)_+^2+z_i V_i\ge z_i-z_i^2/12\).

Expanding the square and using \(\sum\ell_i(1-m_i)=1/2\), \(\sum\ell_i(1-m_i)^2=1/3-\sum\ell_i^3/12\) gives exactly
\[
 K/2-K^2/36+A\sum_i\ell_i^2+B\sum_i\ell_i^3+
 C\sum_{i<j}\ell_i\ell_j^2,\qquad
 A=\gamma(1-K/6),\quad
 B=K^2/144+\gamma(K-\gamma)/12,\quad C=K\gamma/6 .
\]
All coefficients are positive. There are \(n\le5\) cells. If \(n=1\), substitute the single unit length. Otherwise set \(a=n-1,\ z=\ell_n\), so \(0\le z\le1-a\delta\). By convexity the second and third moments are bounded below by \((1-z)^2/a+z^2\) and \((1-z)^3/a^2+z^3\). For the mixed moment, pairs entirely before the last cell contribute at least \(\binom a2\delta^3\), while pairs ending at the last give exactly \((1-z)z^2\). Substitution yields a cubic in \(z\) for each of \(n=2,3,4,5\). The four cubics minus one have positive Bernstein coefficients on one chart each for \(n=2,3,5\) and two equal half-charts for \(n=4\). The minimum over their coefficients and the one-cell margin is \(1713418125176/2574920654296875>0\). The accompanying standalone signed-rational replay computes and checks all 21 coefficients. This proves the claimed inequality. For the simpler threshold \(1/4\), \(K=2,\gamma=2/3\), at most four cells and \(\sum\ell_i^2\ge1/4\); the first two positive terms give \(8/9+(4/9)/4=1\) directly.
