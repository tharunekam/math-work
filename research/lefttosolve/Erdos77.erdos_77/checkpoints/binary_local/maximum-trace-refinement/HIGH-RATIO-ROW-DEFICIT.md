# High critical Ramsey ratios force a mixed-neighborhood deficit

Write \(R_k=R(k,k)\). Take a two-color critically sized graph \(G\) with \(N=R_{k+1}-1\) vertices and no monochromatic \(K_{k+1}\). Set \(m=N-1\), \(M_{uv}=|N_R(u)\cap N_B(v)|\), and take \(D=\max_{u,v}M_{uv}\). Each mixed neighborhood avoids a monochromatic \(K_k\), so \(D\le R_k-1\). Define the largest row deficit
\[
K=\max_u\sum_{v\ne u}(D-M_{uv}).
\]
The cap is invariant under interchanging the colors. For the row-deficit conclusion, orient the common majority color red before taking the maximum row sum. With an externally fixed labeling, the conclusion is that either a row or a column has the stated deficit.

## The second moment on an arbitrary subset

Suppose \(m>8D\). The anchored cut formula and the pole-reversal argument give the same strict majority color at every vertex. Orient this color red, and write \(d_u\) for its degree. Then \(d_u(m-d_u)\le mD\) and \(d_u\ge m/2\). For \(m\ge300\) this implies \(20d_u\ge17N\). This scalar implication has a strict kernel receipt.

For any nonempty \(S\) of size \(s\), let \(a_x=|N_R(x)\cap S|\), \(d_S=s^{-1}\sum_{u\in S}d_u\), \(E=\sum_{x\in S}a_x\), and \(\Gamma_S=\sum_{u\ne v\in S}(D-M_{uv})\le sK\). Count ordered two-edge red walks with both endpoints in \(S\). A pair of distinct endpoints \(u,v\) has \(d_u-M_{uv}-\mathbf1_{uv\text{ red}}\) common red neighbors. A coincident pair has \(d_u\). Thus
\[
\sum_x a_x=s d_S,\qquad
\sum_x a_x^2+E+Ds^2=s^2d_S+Ds+\Gamma_S .
\]
Let \(\delta=d_Ss^2/N-E\). Centering the square gives the exact formula
\[
\sum_x(a_x-sd_S/N)^2=Ds+\delta+\Gamma_S+
\bigl(d_S(m-d_S)/N-D\bigr)s^2.
\]
The function \(z(m-z)\) is decreasing on the red-majority interval. Therefore \(d_S(m-d_S)\le\min_{u\in S} d_u\,(m-\min_{u\in S}d_u)\le mD\), and the final coefficient is at most \(-D/N\). Cauchy–Schwarz over the vertices of \(S\) gives \(\delta^2\le s[(D+K)s+\delta]\). It follows that \(\delta\le(1+\sqrt{D+K})s\), also when \(\delta<0\). A vertex in \(S\) consequently has at least
\[
(17/20)s-(1+\sqrt{D+K})
\]
red neighbors inside \(S\).

An integer version avoids any spectral theorem or Cauchy–Schwarz. Write \(T=\sum_{u\in S}d_u\), \(Z_x=T-N a_x\), and \(C=D+K\). The centered identity above yields
\[
\sum_x Z_x^2\le N^2 Cs+N\sum_{x\in S}Z_x .
\]
If \(Z_x>NL\) throughout \(S\), with \(L\ge1\) and \(L(L-1)\ge C\), then \(Z_x^2-NZ_x>N^2C\) for every \(x\in S\). Summing contradicts that inequality. Thus some \(x\in S\) has \(T\le N(a_x+L)\). Taking \(L=2+\lfloor\sqrt C\rfloor\) keeps every subsequent greedy step integral.

## The critical-scale alternative

Starting at all vertices, greedily choose a red vertex and restrict to its remaining red neighbors. If \(N(17/20)^k>k(1+\sqrt{D+K})\), there is a vertex left after \(k\) selections, producing a red \(K_{k+1}\). Consequently a critical avoider with \(m>8D\) satisfies
\[
N(17/20)^k\le k(1+\sqrt{D+K}).
\]

Erdős’s first-moment lower bound gives \(N\ge 2^{\lfloor(k-2)/2\rfloor}\). For every \(k\ge724\), direct integer arithmetic and an induction in steps of two give
\[
4k^2\,20^{2k}<2^{\lfloor(k-2)/2\rfloor}17^{2k}.
\]
This inequality has a stock, exit-zero kernel receipt. The preceding two inequalities imply \(D+K>N\) at every such high-ratio scale. In particular a graph with all off-diagonal intersections equal to \(D\) cannot be a high-ratio critical graph in this range. In general, when \(N(17/20)^k/k\ge2\), the quantitative lower bound is
\[
D+K\ge N^2(17/20)^{2k}/(4k^2).
\]
Here \(k\le 2\log_2N+3\), so the right side is \(\Omega(N^{2+4\log_2(17/20)}/(\log N)^2)\). The exponent exceeds one. A ratio jump larger than eight therefore forces a polynomially superlinear total shortfall in the mixed intersections of some row, measured against the graph's actual maximum.

The general graph identities, the induced-subset greedy argument and the registered limit theorem have distinct verification requirements. The auxiliary integer bounds have kernel receipts. The exact subset moment identities and inequalities were independently enumerated on all 33,866 labeled graphs of orders two through six and all 2,097,150 nonempty induced subsets. The graph-level Lean composition is in progress. The argument does not exclude infinitely many high-ratio scales with large row deficits, and does not establish a limit.
