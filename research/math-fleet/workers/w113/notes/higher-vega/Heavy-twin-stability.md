# Linear stability for large subsets and a sparse-half interval for heavy twin classes

Write \(\beta_q\) for the minimum unordered edge mass of a physical selection of mass \(q\) in a finite triangle-free graph with normalized vertex weights. The balanced complete bipartite graph has \(\beta_q=L(q)=(2q-1)/4\) for \(q\ge1/2\).

## Recovering a bipartition from one local density

Fix \(p_0=579/1000\) and \(p_0<q<1\). For every sufficiently small \(e\ge0\), a graph with \(\beta_q\ge L(q)-e\) has a bipartition into a maximum neighbourhood \(W\) and its complement \(U\), with missing cross-edge mass and total internal edge mass both \(O_q(e)\). In particular equality characterizes the balanced complete bipartite graph for every such real \(q\), with no degree or regularity assumption. The following inequalities specify the constants. The only local-density input is the published upper bound at the **single** mass \(p_0\). [Balogh, Clemen and Lidický, Theorem 1.3](https://lidicky.name/pub/10problems.pdf).

Let \(w=|W|=\Delta\), so \(W\) is independent. Extending a selector of mass \(p_0\) to mass \(q\) adds at most \((q-p_0)\Delta\) unordered edge mass. One can add fractions successively, or integrate the derivative along a linear augmentation. The published bound at \(p_0\) gives
\[
      w\ge \tfrac12-e/(q-p_0).
\]
For positive \(\beta_q\) one has \(w<q\), since otherwise \(W\) alone contains a selection of size \(q\). For \(e<(1-q)(q-p_0)/2\) one also has \(w>q/2\). Take all of \(W\), together with the constant fraction \((q-w)/(1-w)\) of \(U\).

Let \(M\) be the missing mass between \(W\) and \(U\); for \(x\in U\) write \(m(x)=w-d_W(x)\). For every edge \(xy\) inside \(U\), disjointness of its two endpoint neighbourhoods in \(W\) gives \(m(x)+m(y)\ge w\). Thus for every subweight \(X\le U\) of mass \(r\), summation over its actual edges gives
\[
       w\,e(X)\le r\sum_x X_xm(x).
\]
In particular \(e(U)\le (1-w)M/w\). For the proportional subweight above, of mass \(q-w\), one obtains
\[
 \beta_q\le w(q-w)-K(w,q)M,\qquad
 K(w,q)=\frac{q-w}{1-w}\frac{2w-q}{w}>0.
\]
This is a bound on the original graph, including weights split between a selection and its complement. It proves, whenever \(e\) is sufficiently small that \(w>q/2\),
\[
 \tfrac12-\frac e{q-p_0}\le w\le \tfrac12+\frac e{1-q},
 \qquad
 M\le\frac{(1-p_0)e}{(q-p_0)K(w,q)} .
\]
Indeed \(w(q-w)=L(q)-(1-q)(w-1/2)-(w-1/2)^2\). At any fixed \(q\in(p_0,1)\) the displayed bounds keep \(K(w,q)\) bounded away from zero as \(e\to0\). At \(e=0\) they force \(w=1/2\), \(M=e(U)=0\). These statements on real vertex weights follow from the published asymptotic inequality by rational blow-up and a finite-dimensional limit. One may replace \(p_0\) by any smaller-than-\(q\) mass at which the same bipartite upper bound is known.

## A quantitative consequence at half mass

Every finite weighted triangle-free graph with an independent twin class of mass at least
\[
                      \frac15-4\cdot10^{-13}
\]
has a physical half of unordered edge mass at most \(1/50\). Equality characterizes the balanced complete five-cycle among these graphs. An ordinary graph in this regime therefore has a sparse floor half; equality of its discrete minimum occurs precisely on the balanced complete five-cycle with even class sizes. More generally, the proof needs an independent set \(A\) of the stated mass whose union of neighbourhoods is independent. Its members may have distinct neighbourhoods. In the discrete threshold condition cardinalities are divided by \(n\).

Write \(s=4\cdot10^{-13}\). Assume \(\beta_{1/2}\ge1/50\). The independence ratio is at most \(2/5\) by [Razborov, Theorem 3.6](https://doi.org/10.1070/SM9615) and the independent-half observation. Let \(a=w(A)\), \(d=w(N(A))\le2/5\), \(b=1-a-d\) and \(B=V\setminus(A\cup N(A))\). By [the one-fifth argument](Independent-antineighbourhood.md), \(a>1/5\) would give a strict saving, so \(1/5-s\le a\le1/5\). Set \(p=(1/2-a)/b\). If \(p<579/1000\), scaling the local-density selector at \(579/1000\) in \(B\) gives energy less than \(1/50\). Thus \(p\ge579/1000\), and applying that theorem at \(p\) gives
\[
             d(1-d)\ge 2/25+a(1-a)\ge 6/25-3s/5-s^2 .
\]
Since \(d\le2/5\), the identity \(6/25-d(1-d)=(2/5-d)(3/5-d)\) implies \(d\ge2/5-4s\). Consequently \(2/5\le b\le2/5+5s\), and \(p\le3/4+5s/2\).

Give \(H=G[B]\) mass one by renormalizing. Taking all of \(A\) incurs no edges to \(B\), so \(\beta_p(H)\ge(1/50)/b^2\ge1/8-25s/8\), where the last inequality is the tangent bound for the convex reciprocal square. Mass augmentation costs at most the amount added, so \(\beta_{3/4}(H)\ge1/8-6s\). Apply the preceding maximum-neighbourhood estimates at \(q=3/4\), taking \(p_0=3/5\) and \(e=6s\). The maximum neighbourhood \(W\) has mass between \(1/2-40s\) and \(1/2+24s\), hence between \(49/100\) and \(51/100\). In this range \(K(w,3/4)>1/5\) and \(w(3/4-w)\le1/8+10s\). There is at most \(80s\) normalized missing mass across \(W,U\), and at most \(84s\) inside \(U\), where \(U=B\setminus W\). Restoring the physical weights multiplies these two bounds by \(b^2<17/100\).

For any vertex \(z\) of the independent set \(N(A)\), its neighbours in \(W\) are anticomplete to its neighbours in \(U\). Thus its two physical attachment masses \(h_W,h_U\) satisfy \(h_W h_U\le (17/100)80s\). Assign \(z\) to the class allowing its larger attachment and delete its edges to the smaller attachment. Upon also deleting the edges inside \(U\), the cyclic order \(A,N_W,W,U,N_U\) is a homomorphism to a pentagon. The total unordered deletion is at most
\[
       (17/100)84s+(2/5)\sqrt{(17/100)80s}<10^{-6}.
\]
The [degree-free five-cycle edit theorem at mass one half](minimum-degree/Mean-shortfall-local-density.md) therefore gives a physical half at the exact bound and forces the unique equality case. No positive minimum degree was used. Endpoint rounding and the equality calculation for the balanced cycle give the ordinary assertions.
