# Rank transport for acyclic parity orientations of square-free cubes

Consider a square-free subgraph \(H\subseteq Q_n\), \(n\ge1\). Orient the retained edges from even vertices to odd vertices, and the missing edges from odd to even. Suppose this orientation is acyclic. If \(D(v)=d_H(v)\), \(X=D(v)/n\) for uniform \(v\), and \(p=\mathbb E X\), then
\[
p\le 2-\sqrt2+1/n.
\]
The limiting constant \(2-\sqrt 2\) is the optimal value of the scalar rank-transport relaxation described below. Graph realizability of the extremal probability law, and the unrestricted square-free cube bound, are separate questions.

## A finite rank inequality

Fix a topological order. For even \(u\), order its \(n\) odd neighbors by that order and give them ranks \(1,\ldots,n\), earliest first. If \(uv\) is retained, then the rank of \(v\) at \(u\) is at least \(D(v)\). Indeed, write \(u=v^i\). Every other retained neighbor \(v^j\) of \(v\) gives a distinct odd neighbor \(v^{ij}\) of \(u\). At least one of the edges from \(v^{ij}\) to \(v^i,v^j\) is missing by square-freeness. It points from \(v^{ij}\) to that even vertex, which in turn points to \(v\). Thus \(v^{ij}\) is earlier than \(v\). There are \(D(v)-1\) such vertices. Exchanging the shores and reversing the orientation gives the even-target assertion with reversed topological order.

For any nondecreasing \(\phi:[0,1]\to[0,1]\), sum the rank bound with weight \(\phi\) over all directed retained incidences from each shore in turn. At each center the contribution is bounded by the sum of the \(D\) largest rank weights. In fact its retained neighbors are exactly those last \(D\) neighbors under the order chosen for that shore. Consequently
\[
\mathbb E[X\phi(X)]\le
\mathbb E\left[\frac1n\sum_{r=n-D+1}^{n}\phi(r/n)\right]
\le\mathbb E\left[\int_{1-X}^{1}\phi(t)\,dt\right]+\frac1n.
\]
The second inequality is the upper Riemann sum estimate for a monotone function; the error on the interval is at most \((\phi(1)-\phi(1-X))/n\). In particular the exact finite inequalities for threshold weights are
\[
\sum_v D(v){\boldsymbol 1}_{D(v)\ge s}
\le\sum_v\min\{D(v),n-s+1\},\qquad 1\le s\le n.
\]

## An optimal continuous certificate

Put \(b=1/\sqrt2\), \(a=1-b\). Define \(\phi=0\) on \([0,a]\), on \([a,b]\) take
\[
\phi(x)=\int_{a}^x\frac{1/2-u^2}{u^2(1-u)}\,du,
\]
and take \(\phi=1\) on \([b,1]\). The integrand is nonnegative on the middle interval. There,
\[
\phi(x)-\phi(1-x)=\frac{x-1/2}{x(1-x)}.
\]
Indeed the two derivatives agree on adding the integrand at \(x\) and \(1-x\), and both values are zero at \(1/2\). At \(x=b\) this gives \(\phi(b)=1\), so the three pieces agree continuously. Substitution then gives \(x\phi'(x)+\phi(x)-\phi(1-x)=1\) in the interior of the middle interval.

For \(g(x)=x-x\phi(x)+\int_{1-x}^{1}\phi(t)\,dt\) we obtain \(g(x)=2x\) for \(x\le a\); its derivative vanishes on \((a,b)\) by that identity and on \((b,1)\) by the constant outer pieces. Hence \(g(x)\le2a\) everywhere. Since the finite inequality gives \(p\le\mathbb E g(X)+1/n\), the stated bound follows.

For sharpness within the limiting relaxation, take density \(1/b\) on \([a,b)\) and an atom \(a/b\) at \(b\). Its mean is \(a+(b^2-a^2)/(2b)=2a\). It satisfies
\[
 \mathbb E[X{\boldsymbol 1}_{X\ge t}]\le \mathbb E\min\{X,1-t\}\quad(0\le t\le1).
\]
For \(t<a\) both sides equal the mean. They still agree on \([a,b]\), since on \((a,b)\) both derivatives equal \(-t/b\), and at \(b\) both sides equal \(a\). For \(t>b\) the left side vanishes. Positive linear combinations of threshold tests give all monotone step functions and then all continuous monotone tests by uniform approximation. Thus the continuous certificate cannot be improved using only this family of tests.

## Controlled failures of the shore orders

For arbitrary square-free \(H\), one can fix two independent total orders, one on each shore. At \(v\), call a pair \(\{i,j\}\) defective if both corresponding edges are retained and \(v^{ij}\) is later than \(v\) in its shore order. Let \(B(v)\) count such pairs. Counting candidates as above without a topological hypothesis gives \(D(v)\le r_{v^i}(v)+b(v,i)\) when \(vv^i\) is retained, where \(b(v,i)\) is the number of defective pairs at \(v\) involving \(i\). Each pair is counted twice over directed incidences into its center. The dual function is Lipschitz with constant at most \(L=1/(2a^3)\), since \(x,1-x\ge a\) on \([a,b]\). The same sum therefore gives
\[
 p\le 2-\sqrt2+\frac1n+\frac{2L}{n^2}\mathbb E B(v).
\]
The ranks here depend only on the chosen order of the target shore. The largest-\(D\)-weights inequality remains valid even when the retained neighbors do not occupy those ranks. Hence excess above \(2-\sqrt2\) uniformly bounded away from zero forces a positive normalized number of defective pairs for every two orders. Acyclic parity orientations give zero defects using the forward order on odd vertices and the reverse order on even vertices.

This research lemma concerns Erdős 86 and has a proper additional hypothesis in its exact version. A complementary finite primal and dual give the exact best bound obtainable from the displayed finite rank inequalities.

## Alternating cycles in arbitrary square-free cubes

For every square-free \(H\), order all vertices in any one order and let \(\rho\) be the fraction of cube edges pointing backward in the canonical orientation. Use this order on the odd shore and its reverse on the even shore. Each defective corner from the preceding section belongs to a square with a backward edge: on the odd shore there is a two-step directed path from the opposite corner to the corner in question, and on the even shore the reversed path has that property. In a square there are at most two retained two-edge corners, since the graph omits at least one of its four edges. Each backward edge belongs to \(n-1\) squares, and hence
\[
 \mathbb E B(v)\le 2(n-1)\frac{\rho n2^{n-1}}{2^n}=n(n-1)\rho .
\]
This yields \(p\le 2-\sqrt2+1/n+2L(1-1/n)\rho\) for every order, in particular the one minimizing the number of backward edges. The derivative of the dual on \([a,b]\) is at most \(4+2\sqrt2\): the numerator \(1/2-x^2\) decreases there, and \(x^2(1-x)\) increases up to \(2/3\). On \([2/3,b]\) the ratio is at most \((1/2-4/9)/((4/9)(1-b))<1\), while direct substitution at \(a\) gives \(4+2\sqrt2\). Thus \(L=4+2\sqrt2\) suffices.

There is also a dimension-local conclusion. Fix \(2\le m\le n\) and let \(B_m\) be the finite acyclic density bound in the companion note. Let \(\gamma_m\) be the fraction of uniform coordinate \(m\)-faces containing a directed cycle in the canonical orientation. Restricting to a face agrees with its own parity orientation up to globally reversing every arc. The average density on the faces equals \(p\), and square-freeness gives density at most \(3/4\) in every face by counting its two-dimensional subfaces. Whenever \(B_m<3/4\),
\[
 p\le B_m+(3/4-B_m)\gamma_m .
\]
In particular a sequence with limiting density exceeding \(2-\sqrt2\) has a positive fraction of fixed-dimensional faces containing alternating directed cycles. The dimension and fraction can be chosen from the density gap alone. This is a necessary condition on arbitrary square-free graphs.

## Restricting the scalar criterion to faces

The scalar rank inequalities are closed under uniform face sampling. This limits attempts to improve the relaxation by imposing the same inequalities at every smaller dimension. In dimension \(n\), let \(D\) be any integer-valued probability law on \(\{0,\ldots,n\}\) satisfying the finite threshold inequalities above. Given \(D=d\), draw \(Y\) hypergeometrically by sampling \(m\le n\) coordinates without replacement from \(d\) marked axes. Then \(Y\) satisfies the same inequalities in dimension \(m\).

Indeed fix \(1\le s\le m\), and for \(1\le r\le n\) put \(f(r)=\Pr(\operatorname{Hyp}(n-1,r-1,m-1)\ge s-1)\). This is nondecreasing by coupling the marked sets as nested prefixes. Marking each sampled success in turn gives
\[
 \mathbb E[Y{\boldsymbol 1}_{Y\ge s}\mid D=d]=\frac mn\,d f(d),
\]
where the right side is zero at \(d=0\). If the \(d\) marked ranks are the largest \(d\) of \(1,\ldots,n\), the number of sampled marked ranks of sample rank at least \(s\) is exactly \(\min(Y,m-s+1)\). Conditioning each such rank to be sampled yields
\[
 \mathbb E[\min(Y,m-s+1)\mid D=d]=\frac mn\sum_{r=n-d+1}^nf(r).
\]
The original rank tests apply to every nondecreasing weight by positive combinations of threshold indicators. They therefore give the assertion. In particular even the optimizing finite LP probability laws pass the complete family of these smaller-dimensional scalar tests.

Likewise for a probability law \(X\) on \([0,1]\) satisfying the continuous threshold inequalities, draw \(Y\mid X=x\sim\operatorname{Bin}(m,x)\). The finite test is precisely the continuous test \(f(x)=\Pr(\operatorname{Bin}(m-1,x)\ge s-1)\). Pointing a successful trial gives the first identity above with \(mxf(x)\); integrating the derivative of \(\mathbb E\min\{\operatorname{Bin}(m,x),m-s+1\}\), or conditioning on the rank of a uniform point in \(m\) samples on \([0,1]\), gives \(m\int_{1-x}^1 f(t)\,dt\) for the second. Improving the scalar relaxation requires more information about the graph than these aggregated tests.

## A limitation for the vacancy-price reduction

Acyclicity excludes the square pattern of two opposite retained edges, since that pattern is a directed four-cycle. Writing \(v\) for the empty-square fraction, an actual acyclic square-free graph consequently satisfies
\[
 v=\frac{\mathbb E(2D-n)^2-n}{n(n-1)}\qquad(n\ge2).
\]
To verify this, average the product of two distinct directional signs (retained \(+1\), absent \(-1\)) at a uniform corner. Its average over the four corners of a square is \(1\) for an empty square and \(0\) for the possible one-edge, adjacent-two-edge, and three-edge patterns. Expanding the square of the sum of the \(n\) signs gives the formula.

Even with this moment identity, the scalar transport inequalities cannot prove any single linear vacancy price \(p\le1/2+\lambda v+o(1)\) uniformly over the acyclic class. The obstruction here is a family of feasible relaxation laws. For \(n=2m\), \(0<h<m\) integral, put \(A=m-h,\ B=m+h,\ q=A/B\), and take \(D=B\) with probability \(q\), otherwise \(D=A\). Below or at threshold \(s=A\) both sides of the rank test are \(\mathbb E D\). For \(A<s\le B\) the left side equals \(qB=A\) and the right side is at least \(A\). Beyond \(B\) the left side is zero. All uniform face restrictions therefore pass as well. The implied values are
\[
 p=\frac12+\frac hn-\frac{4h^2}{n(m+h)},\qquad
 v=\frac{4h^2-n}{n(n-1)}.
\]
For \(h/n\to t>0\) with \(t\) small these give \(p-1/2=t-O(t^2)\) and \(v\to4t^2\). Choosing \(t\) sufficiently small for any fixed \(\lambda\) gives a strict limiting violation of the desired linear inference.

The law even admits symmetric fractional retained-edge incidence data with the directional-rank restriction at both ends. In units of incidence count per random center, give \((B,B)\) mass \(qA\), both \((B,A),(A,B)\) mass \(q(B-A)\), and \((A,A)\) mass zero. The \(B\)-row sums to \(qB\), and the \(A\)-row to \((1-q)A\). Each \(B\)-center can put its \(A\) high-degree neighbors at its top \(A\) ranks, and its \(B-A\) other retained neighbors at the next \(B-A\) ranks. Each \(A\)-center can put all its retained neighbors of degree \(B\) at its top \(A\) ranks. Since \(A+B=n\) the target-degree lower bounds on all those ranks hold. This supplies consistent two-end marginals. No cube or ordering realizing the fractional construction is asserted.
