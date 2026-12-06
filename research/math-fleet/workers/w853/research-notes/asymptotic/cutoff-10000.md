# The natural order is uniquely minimizing in all dimensions from 10,000

Let \(A_{ij}=f(|i-j|)\) for a permutation of the positive path bands fixing zero, \(D_{ij}=|i-j|\), and \(L=\sum_d(f(d)-d)^2\). For every \(n\ge10000\),
\[
             \log(\operatorname{per} A/\operatorname{per}D)\ge L/(256n^2).
\]
The case \(n\ge425000\) was already established in cutoff-425000.md. For \(10000\le n\le425000\), capacity-displacement-024.md covers \(L/n^2\ge.24\). The zero-displacement case is equality. In the remainder put \(z=.24,\ N=10000,\ \rho=\sqrt{z/N},\ \tau=\sqrt{L/n}\).

Throughout the interpolation the preceding static enclosure gives scale bounds \(l=1.06,\ m=2.58,\ e=1.11\) (lower, upper, endpoint upper, in units \(1/n\)), stochastic entry maximum \(s/n,\ s=5.08\), and row overlap \(\alpha=.284\). At the endpoint the exact existing capacity inequality is \(\log(\operatorname{cap}A/\operatorname{cap}D)\ge l^2 L/n^2\); retaining this computed floor instead of the earlier global floor is important in this range.

The proof of cutoff-425000.md bounds the adverse change of the permanent of the stochastic scaling relative to the capacity gain. Here are all changes needed to reuse its estimates. In the spatial shift giving \(n^2\max|\Delta u|\), each of the two end terms has \(|\delta_d|/n\le\sqrt{z}\), so take
\[
 D_0=m^2(m+2e\sqrt z)/(1-\sqrt2 m^2\rho)<26.
\]
In the summed shift, the reflected natural part costs \(mn/2\) and the two boundary scales are at most \(e/n\), yielding \(D_1=m^2(m/2+2e\rho)/(1-2m^2\rho)<9.27\) for \(n\sum|\Delta u_i|\). Adjacent stochastic row or column differences have 1-norm at most \((32+19t\tau)/n\). In the two uses of \(\tau^2/n\), the upper bound is now \(z=.24\).

For the omitted minors use a fixed deletion depth \(R=250\). Let \(G_r=n(\Gamma_r-1)\) for the one-index exchange ratio. For any pair of retained columns, the fraction of mass removed is at most \(q_r=sr/n\), and the overlap of the remaining renormalized columns is at least \(\alpha-q_r\). The same holds for rows. The common-child contraction yields
\[
 G_r \le [sr+(1-\alpha+q_r)G_{r+1}]/(1-q_r).
\]
Bound \(q_r\le sr/N\) separately at each step. The crude two-edge matching injection of adjacent-deletion-ratios.md gives \(G_R\le2n(sn/l^2)^2\). Since this computation is needed only up to 425000, evaluate this last majorant at 425000. The denominator in every recursion is positive. Round upwards to six decimal places after every one of the 249 steps. For \(r=1,\ldots,5\) the exact replay gives majorants \(65.186254,\ 83.841546,\ 102.642567,\ 121.593340,\ 140.698830\). The distinct-column permutation expansion of each fixed set of \(r\) rows yields
\[
 n|M_r-1|\le (67,176,330,534,788)_r.
\]
Namely, use \((1+G_r/n)^r/(1-s\binom r2/n)\) as an upper bound and \((1+G_r/n)^{-r}\) as a lower bound, with the excess times \(n\) largest at \(N\). For the centered single-index families at depths two through five use \(48,61,75,77\) respectively in the units of the previous proof; subtract the incident entry sum at depths two, three and four, and use the centered fifth minor at depth five.

Use exactly the weighted common-child recursion in cutoff-425000.md, including its full cross-row product, squared-row difference, missing endpoints and the two recovered nonnegative terms. In the outer weighted bound put \(\beta=.0331>\sqrt{2(.656)}(z/N)^{1/3}\), and use \(K_1+2s+s^2/N\) to bound \(n|Z|\). The independently executable rational ledger evaluates every nonnegative polynomial coefficient and its integral using the preceding majorants. Including both lost-endpoint terms, the recovered bands, and powers of \(1/n\), the normalized adverse correction is **at most .964733** times \(L/n^2\). Since \(1.06^2-.964733>1/256\), subtracting the correction from the endpoint capacity estimate proves the claim.

The rational computation can be replayed with `node cutoff-10000.js`. It is a mathematical bound on the unrestricted permanent. The registered theorem also ranges over the smaller dimensions.
