# Independent sets and their antineighbourhoods in the sparse-half problem

Let \(G\) be a finite triangle-free graph with nonnegative vertex weights of total one. For an independent set \(A\), write \(a=w(A)\), \(d=w(N(A))\), and let \(B\) be the vertices in neither set, of mass \(b=1-a-d\). Write \(\beta(G)\) for the minimum unordered energy of a physical fractional half. Assume \(a<1/2\), since otherwise there is an independent half.

* If \(a\ge1/5\) and \(d\le2/5\), then \(\beta(G)\le(2/9)(1/2-a)^2\le1/50\). Consequently **every weighted triangle-free graph with an independent twin class of mass at least one fifth has a sparse half**, without a degree condition. One fifth is attained by a class of the balanced complete pentagon. This does not assert optimality of the sufficient mass.
* Suppose \(d\le1/2\) and the normalized graph on \(B\) has a sparse half. If \(d\le 38a/25\), then \(\beta(G)\le1/50\). This gives a necessary independent-set expansion inequality in a counterexample whenever the indicated antineighbourhood is already solved.
* For the same \(B\) and \(d\le1/2\), the alternative \(d\le3a-1/5\) also guarantees a sparse half. For \(a\ge89/1000\) there is an independent sufficient condition using only \(d\le1/2\) and \(d(1-d)-a(1-a)\le2/25\); this last condition needs no prior sparse half on \(B\).

For the original sixteen-site Vega graph a hypothetical violating weight has \(w_i<1/5\) at every site, and at every positive site it satisfies both strict inequalities
\[
                 (Aw)_i>\frac{38}{25}w_i,\qquad
                 (Aw)_i>3w_i-\frac15.
\]
Indeed its independence ratio must be below \(2/5\) by [Razborov, Corollary 3.7](https://doi.org/10.1070/SM9615), and each neighbourhood is independent. Every physical site has at least four other adjacent sites in the literal sixteen-site graph. Its antineighbourhood therefore has at most eleven sites, whereas all fifteen [minimal residual supports](Residual-fractional-colourings.md) have twelve. The existing positive support results into the full original thirteen-site graph and the published double-apex-deleted graph give a sparse half for all weights on any such antineighbourhood. The assertion for a given independent set \(A\) also applies to the sixteen-site graph if its union of neighbouring sites has mass at most one half and the complementary support is covered. These are full-dimensional regions on the original capacities.

## Filling a half without touching the neighbourhood

Take all of \(A\), and fill the remaining mass \(r=1/2-a\) inside \(B\). This is possible whenever \(d\le1/2\). All energy lies in \(B\). For \(p=r/b\ge p_0=579/1000\), the published local-density theorem on triangle-free graphs supplies mass \(p\) at normalized cost at most \((2p-1)/4\). In physical units this is
\[
       \frac{b(2r-b)}4=\frac{d(1-d)-a(1-a)}4 .
\]
For \(p\le p_0\), scale the selector of mass \(p_0\) down uniformly; the cost is at most \(C r^2\) where \(C=(2p_0-1)/(4p_0^2)\). At \(a=89/1000\), \(C(1/2-a)^2<1/50\); the expression decreases with \(a\) up to one half. The local-density theorem for normalized positive real weights follows from rational blow-ups at arbitrarily large orders and compactness of the finite box of physical selectors. One may first take rational sampling proportions and pass to the desired real mass. [Balogh, Clemen and Lidický, Theorem 1.3](https://lidicky.name/pub/10problems.pdf).

In the one-fifth case \(p\le3/4\) follows from \(3d\le1+a\). Applying the same scaling at \(3/4\) gives \(2r^2/9\). A twin class has the neighbourhood of any one of its vertices, so if \(d>2/5\) the independence ratio exceeds \(2/5\) and Razborov already gives the half. This proves the unrestricted twin-class corollary.

## Small independent sets

It remains to establish the expansion statement for \(0<a\le89/1000\). We may assume the full graph has independence ratio less than \(2/5\). Thus every vertex degree is at most \(2/5\). If \(d\le a\), a sparse half in \(B\) scales down to mass \(r\) at cost at most \(4r^2/50\). Otherwise put \(u=d-a>0\). The physical half inside \(B\) has mass \(b/2\), energy \(e\le b^2/50\), and needs another \(u/2\) of mass. Add the fraction \(t=u/b\) of its entire complement within \(B\).

For a fractional selector the two complementary subweights can overlap on the same site; splitting each site into two independent twins of those subweights gives the identical bilinear costs. Summing the degree upper bound over the selected mass shows that its cross mass to the complementary subweight is at most \(b/5-2e\). Weighted Mantel bounds the unordered energy of the complementary mass by \(b^2/16\). Consequently, whenever \(t\le1/2\), the enlarged energy is at most
\[
       (1-2t)e+\frac{bt}{5}+\frac{b^2t^2}{16}
       \le \frac{b^2}{50}-\frac{bu}{25}+\frac{u}{5}+\frac{u^2}{16}.
\]
With \(d\le(38/25)a\), \(a\le89/1000\), one has \(t<1/2\). At fixed \(a\) the displayed upper estimate is increasing in \(d\), since its derivative is \(1/5-2b/25+(1/25+1/8)u>0\). Substituting \(d=38a/25\) gives a convex quadratic in \(a\). Its value is \(1/50\) at zero and strictly smaller at \(89/1000\), by exact integer comparison. This proves the small-set case.

For \(a\ge89/1000\) and \(d\le\lambda a\), \(\lambda=38/25\), the local-density calculation covers \(p\le p_0\). For \(p\ge p_0\), use \(a\ge d/\lambda\) and \(a\le1/2\) to obtain
\[
 \frac{d(1-d)-a(1-a)}4
 \le \max_x \frac{x(1-x)-(x/\lambda)(1-x/\lambda)}4
 =\frac{\lambda-1}{16(\lambda+1)}=\frac{13}{1008}<\frac1{50}.
\]
For the separate line \(d\le3a-1/5\), the expansion result already covers \(a\le 5/37\). From \(5/37\) through \(7/30\), use
\[
 (3a-1/5)(1-3a+1/5)-a(1-a)=2/25-8(a-1/5)^2
\]
and monotonicity of \(d(1-d)\) on \([0,1/2]\). For \(a\ge7/30\), Mantel on the remaining selected mass alone gives \(r^2/4<1/50\).

## Bipartite antineighbourhoods on the original graph

When \(G[B]\) is bipartite with side masses \(b_0,b_1\), there is a direct construction without any cited local-density theorem. Take \(A\) and first fill from the larger side of \(B\), whose mass is \(l=\max(b_0,b_1)\). If more is needed, take \(r-l\) from the other side. For \(d\le1/2\) this gives
\[
      \beta(G)\le l(r-l)_+\le \max(0,\,b(2r-b)/4).
\]
The last comparison follows because \(l\ge b/2\) and \(r\le b\). Thus \(d(1-d)-a(1-a)\le2/25\) suffices at **every** independent-set mass \(a\). The side-weight expression can be strictly sharper.

On the full original Vega graph this construction applies to 74 of 79 independent pairs and to **all** 158 independent triples, 137 independent quadruples, 48 independent five-sets and four independent six-sets. The five exceptional two-site masks are 3, 6, 24, 48 and 192 in the original vertex numbering. Restricting to any induced support preserves a valid bipartition. On the minimal representatives 22015, 22526, 24542 and 56286 respectively there are an additional 7, 5, 3 and 4 singleton sites with bipartite antineighbourhood. The same replay reconstructs and checks both independent sides on every positive case.

The [two original full-support examples](independent-antineighbourhood-examples.json) have independence below \(2/5\), minimum degree below \(3/10\) and maximum degree above \(69/200\). One has site-eight weight \(28/133\). The other has largest site below \(1/5\), and site fourteen has mass \(6148/62000\) and degree \(6348/62000\), allowing the expansion test. The [exact replay](verify_independent_antineighbourhood.mjs) checks all sixteen degrees and all 65,536 candidate independent sets, together with the scalar bounds.
