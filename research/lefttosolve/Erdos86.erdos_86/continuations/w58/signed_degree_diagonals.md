# Signed degree and empty diagonals in a square-free cube

Let \(H\subseteq Q_n\) be square-free, \(n\ge2\). Write \(N=2^n\), \(d(x)\) for retained degree, \(t(x)=2d(x)-n\), and \(s=t/n\). Let \(b(x)\) and \(h(x)\) count the incident geometric squares with zero and two retained edges, respectively. Let \(v,z\) be the corresponding fractions of all geometric squares. Put \(r=2b/n^2\), \(q=\mathbb E r=(n-1)v/n\), and \(c=(n-1)/n\). Expectations without a subscript use the uniform vertex measure; \(s_+=\max(s,0)\) and \(s_-=\max(-s,0)\).

**Finite degree inequality.** On *each* parity class \(\mathcal P\),
\[
 \mathbb E_{\mathcal P}
   \frac{t(x)^2}{n+2b(x)+2h(x)}\le1.                                   \tag{1}
\]
The denominator uses the local two-edge count, including both arrangements of the two sides. Its positivity follows from \(n\ge2\).

**Finite deficit inequality.** If \(u=\mathbb E s_+\), then
\[
 \mathbb E(r s_-)\ \ge\
 u^3-\frac{u}{n}+\frac{2q}{n}-2c^2 z.                                  \tag{2}
\]
In particular, for any sequence of square-free cubes with dimensions tending to infinity, \(z\to0\), and \(2p-1\to\mu>0\), every subsequential limit \(L\) of \(\mathbb E s_-\) satisfies
\[
 L\ge(\mu+L)^3.
\]
Thus the lower tail has positive mass of order at least \(\mu^3\). This conclusion applies to arbitrary such graphs without a maximality assumption. It rules out the case in which almost all normalized degrees approach or exceed \(1/2\) while the density stays super-half and two-edge squares have vanishing frequency. The unrestricted problem still permits substantial degree deficits and two-edge squares.

## Signed two-step paths

Let \(A_{xy}=+1\) on a retained cube edge, \(-1\) on an omitted cube edge, and zero off host edges. The diagonal of \(A^2\) equals \(n\). For vertices at distance two there are exactly two length-two paths through their square. Their sign products agree precisely when the square contains an even number of retained edges. For an empty square both are positive. For a two-edge square they agree with a common sign in \(\{+1,-1\}\) which may depend on the chosen diagonal. Odd squares contribute zero. All other off-diagonal entries vanish.

Set \(U=A/n\) and \(P=2B/n^2\), with \(B\) the adjacency of the diagonals of empty squares. Then
\[
 U^2=n^{-1}I+P+E,\quad U\mathbf1=s,\quad P\mathbf1=r,
 \qquad |E|\mathbf1=2h/n^2,\quad \mathbb E(2h/n^2)=cz.
\]
Here \(|E|\) takes absolute values entrywise. The integer diagonal envelope of \(A^2\) is \(D=n+2b+2h\). For \(g\) supported on one shore, \(Ag\) is supported on the opposite shore. Using \(2|g_xg_y|\le g_x^2+g_y^2\) at every unordered off-diagonal pair gives
\[
 (\textstyle\sum_x t(x)g(x))^2
   =(\textstyle\sum_y (Ag)(y))^2
   \le (N/2)\,\|Ag\|_2^2
   \le (N/2)\textstyle\sum_x D(x)g(x)^2 .
\]
Take \(g=t/D\) on that shore. If \(\sum t^2/D=0\) the claim holds; otherwise cancellation yields (1).

The same bound on both shores, or directly the signed-path calculation and Cauchy–Schwarz on all vertices, yields for every real \(g\)
\[
 (\mathbb E sg)^2\le\mathbb E (Ug)^2
    \le\mathbb E[(1/n+r+2h/n^2)g^2].
\]
Take \(g=\sqrt{s_+}\). Then \(sg=s_+^{3/2}\), Jensen gives \((\mathbb E s_+^{3/2})^2\ge u^3\), and \(0\le s_+\le1\). Hence \(\mathbb E(r s_+)\ge u^3-u/n-cz\). The four-rung count in *empty_square_degree_variation.md*, equation (7), is
\[
 \mathbb E(rs)\le-2q/n+c(n-2)z/n .
\]
Subtract this upper bound from \(\mathbb E(r s_+)\) to obtain (2). Since \(r\le1\) and \(u=\mathbb E s+\mathbb E s_-\), taking limits gives the cubic lower-tail conclusion.

## Empty squares with two prescribed opposite corners

Let \(X\) be any subset of a single shore. Write \(\alpha=|X|/N\). Let \(e_X\) be the fraction of *all geometric squares* that are empty and whose two corners on this shore both lie in \(X\); define \(z_X\) in the same way for two-edge squares. The signed-square calculation for \(g=\mathbf1_X\) gives an exact identity
\[
 \|A\mathbf1_X\|_2^2=n|X|+4(E_X+Z_X^{\pm}),
\]
where \(E_X\) counts the marked empty squares and \(Z_X^{\pm}\) is the sum of the signs of the corresponding diagonals of the marked two-edge squares. Each such unordered diagonal accounts for two symmetric off-diagonal matrix entries. Cauchy–Schwarz on the opposite shore therefore implies
\[
 e_X \ge \frac{4n}{n-1}
                  \bigl(\mathbb E[\mathbf1_X s]\bigr)^2
             -\frac{2\alpha}{n-1}-z_X .                                \tag{3}
\]
The membership of \(X\) can depend on the whole graph.

For example, in the limiting regime of (2) put \(\eta=\mu^3/2\). The vertices with \(s\le-\eta\) carry total deficit at least \(\mathbb E s_- -\eta\). Pick the shore carrying at least half that amount and apply (3). The lower limit of the fraction of empty squares having two opposite corners with \(s\le-\eta\) is at least \(\mu^6/4\). Applying (3) to \(s\ge\mu/2\) on the better shore also gives a lower bound \(\mu^2/4\) for the fraction of empty squares with two such high corners. The two quantitative conclusions mark different events; the estimates do not assert that one square has both pairs.

## Upper and lower degree tails

Fix \(0\le\ell<h<1\). Mark \(X=\{s\ge h\}\), \(L=\{s\le-\ell\}\), and let \(m_h=\mathbb E[s\mathbf1_X]\), \(\alpha_h=\Pr(X)\). Summing (3) on the two shores shows that the number of \(X\)-to-\(X\) empty diagonals divided by the total number \(F\) of squares is at least
\[
     \frac{2n}{n-1}m_h^2-\frac{2\alpha_h}{n-1}-2z.                       \tag{5}
\]
Here an empty square may supply one diagonal on each shore.

Call one of these diagonals bad when both other corners lie outside \(L\). If \(t=ns\), the four corner values of \(t\) then sum to more than \(2n(h-\ell)\). Above an empty face \(f\), let \(a_{f,k}\) count the four retained rungs on a transverse axis \(k\). The exact corner identity gives \(\sum_{x\in f}t(x)=-8+2\sum_{k}(a_{f,k}-2)\). The positive excess budget summed over all empty faces is at most \(2(n-2)Fz\), by equation (4) in *empty_square_degree_variation.md*. Thus there are at most \(4(n-2)Fz/[n(h-\ell)+4]\) bad diagonals, allowing two per square.

For each remaining diagonal choose an \(L\)-corner among its two other corners. Its edges to the two marked endpoints are both missing. Each fixed missing \(X\)-to-\(L\) edge, with high endpoint \(x\), can be charged at most \(n-d(x)-1\) times: the other missing direction at \(x\) determines the square. There are at most \((nN/2)\mathbb E[(1-s)\mathbf1_L]\) possible missing edges with low endpoint. Consequently (5) implies
\[
 \frac{2n}{n-1}m_h^2-\frac{2\alpha_h}{n-1}-2z
 \ \le\ \frac{(n(1-h)-2)_+}{n-1}\,
            \mathbb E[(1-s)\mathbf1_L]
          +\frac{4(n-2)z}{n(h-\ell)+4}.                                 \tag{6}
\]
This derivation counts every missing edge to the low corner once for each of the two endpoints of the marked diagonal.

If \(z\to0\), every weak limit \(S\) of \(s\) satisfies for \(0<h<1\)
\[
 (1-h)\,\mathbb E[(1-S)\mathbf1_{\{S\le-h\}}]\ \ge\
      2\bigl(\mathbb E[S\mathbf1_{\{S\ge h\}}]\bigr)^2 .                  \tag{7}
\]
Take continuity thresholds \(h'<h\), \(\ell<h'\) tending up to \(h\) in (6). Bounded convergence includes both endpoint atoms. The inequality forces \(\Pr(S=1)=0\), and the essential positive endpoint cannot exceed the magnitude of the essential negative endpoint. In particular \(\Pr(S\le-h)\ge(\mathbb E[S\mathbf1_{\{S\ge h\}}])^2/(1-h)\).

## Variation of the magnitude of the degree

There is an exact alternative if \(h=0\) throughout the cube and \(|t|\) is a constant \(k\). The squared adjacency identity at the all-one vector shows that \(\mathbb E(n+2b)=\mathbb Et^2=k^2>0\). Averaging (1) over the two shores gives \(\mathbb E[k^2/(n+2b)]\le1\). By the equality condition for the arithmetic and harmonic means, \(n+2b(x)=k^2\) at every vertex. If \(b=0\), then \(k^2=n\). If there is an empty square, the graph is actually regular of degree \((n-k)/2\). Indeed \(At=A^2\mathbf1=k^2\mathbf1\), and every diagonal vertex has the same \(B\)-degree \(b=(k^2-n)/2>0\). Consequently
\[
 0=k^2\|t\|_2^2-\|At\|_2^2
   =\sum_{x,y}B_{xy}(t(x)-t(y))^2 .
\]
Each empty diagonal therefore joins two vertices with equal signed degree. Around an empty square the signed degrees have cyclic form \(a,c,a,c\) with \(a,c\in\{-k,k\}\). Their sum is at most \(-8\) by the four-rung bound, forcing \(a=c=-k\). Every vertex lies on an empty square since \(b>0\). In particular \(p\le1/2-1/n\).

This alternative is stable in the cofinal regime. Suppose \(z\to0\) and \(\mathbb E s\to\mu>0\). Then
\[
 \liminf \operatorname{Var}(|s|)\ge\mu^4/4.                              \tag{4}
\]
To prove this, pass to a subsequence along which all bounded scalar statistics below converge. Write \(m=\mathbb E|s|\), \(D=(n+2b+2h)/n^2\), and \(\kappa=\mathbb E D\) at each finite stage. Since \(b+h\le\binom n2\), \(0<D\le1\). Formula (1) and completion of a square give
\[
 \mathbb E\frac{(mD-\kappa|s|)^2}{D}
       =\kappa^2\mathbb E(s^2/D)-\kappa m^2
       \le\kappa(\kappa-m^2).
\]
The signed two-step identity gives \(|\kappa-\mathbb E s^2|\le2cz\); moreover \(\|D-r\|_2\to0\) since \(2h/n^2\le1\) and its mean is \(cz\). In the limit use the symbols \(q,m,\delta\) for the limits of \(\mathbb E r,\mathbb E|s|,\operatorname{Var}(|s|)\). Thus \(q=\lim\mathbb E s^2\ge\mu^2\), \(m\ge\mu\), and \(\delta=q-m^2\). Because \(mD-\kappa|s|\) has zero mean, the preceding estimate and the \(L^2\) triangle inequality yield
\[
 m\lim\sqrt{\operatorname{Var}(r)}
 \le (\sqrt q+q)\sqrt\delta.
\]
On the other hand the empty-corner budget gives \(\limsup\mathbb E rs\le0\). Cauchy–Schwarz gives \(\mu q\le \sqrt q\lim\sqrt{\operatorname{Var}(r)}\), using \(\operatorname{Var}(s)\le\mathbb E s^2\). Combining gives
\(\sqrt\delta\ge\mu m/(1+\sqrt q)\ge\mu^2/2\), as \(q\le1\). Thus permitting the centered degree to change sign while its absolute value concentrates cannot support a positive limiting surplus when two-edge squares are sparse.

## Exact replay

Run `node signed_degree_diagonals.js` and compare stdout with `signed_degree_diagonals.json`. The replay uses integer masks, both shore orientations, and integer denominators for (1)–(3). It exhausts all square-free graphs on \(Q_2,Q_3\) and all choices of a single-shore mark in each, then checks four higher-dimensional examples with the stated mark families. It also checks the mod-two identity
\[
 b(x)+h(x)\equiv \binom n2+n\,d(x)+\sum_{y\sim_{Q_n}x}d(y)\pmod2 ,
\]
obtained by adding the incident face parities. The executable establishes finite test results; the displayed arguments prove the inequalities in all dimensions.
