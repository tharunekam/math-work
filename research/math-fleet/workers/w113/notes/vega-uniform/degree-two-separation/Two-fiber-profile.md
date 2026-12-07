# Exact sparse halves on the two-fiber four-chromatic family

Give each of \(u_i,v_i\) capacity \(A\) and each of \(L_i,R_i\) capacity \(B\) in the 20-vertex graph of **Sharp-three-tenths.md**, where \(A,B\ge0\), \(A+B>0\). The minimum unordered edge cost of a true half, divided by the square of the total mass, is
\[
 \min\left\{\frac{s}{20},\frac{1-s+s^2}{50}\right\},
 \qquad s=\frac A{A+B}.
\]
At equal fiber sizes the value is \(3/200\). On the quadratic branch the exact shortfall from \(1/50\) is \(s(1-s)/50\), including every ratio \(A\ge B\). The first expression realizes the minimum for \(s\le(7-\sqrt{33})/4\), and the second for \(s\ge(7-\sqrt{33})/4\).

For positive integers \(A,B\) the proper blow-up has \(10(A+B)\) vertices, chromatic number four and minimum degree \(3(A+B)\). An exact half has minimum edge count
\[
 \min\{5A(A+B),\,2(A^2+AB+B^2)\}.
\]
Both candidate expressions are attained by literal unions of five positive fibers and five ghost fibers. The first uses all \(v_i\) and all \(L_i\). This selects five positive edges, five mixed edges and zero ghost edges. The second uses \(u_0,v_0,v_1,u_3,v_3\) and \(L_0,R_0,R_1,L_3,R_3\), inducing two edges of each type.

## Maximum weighted minimum degree of the host

Let \(G\) be the set of ten ghosts and let \(w\) be any nonnegative weighting of total one on the twenty labels. Every positive vertex sees three ghosts, and every ghost sees three ghosts. Thus
\[
 \frac1{10}\sum_{g\in G}\deg_w(g)
 =\frac1{10}\sum_v w(v)|N(v)\cap G|=\frac3{10}.
\]
The minimum weighted degree is consequently at most \(3/10\) for every weighting. In a two-fiber weighting every ghost attains the mean, while a positive vertex has degree \((4A+3B)/(10(A+B))\). All two-fiber weightings attain the largest possible minimum degree of this fixed host.

## Lower bound for all real ratios

The endpoint reduction by pairwise concave mass transfer applies to arbitrary real capacities. When \(B>0\), divide capacities by \(B\) and write \(k=A/B\). An endpoint has a set \(T\) of \(a\) full positive labels, a set \(J\) of \(b\) full ghosts, and a pivot \(p\) in neither selected set. Its residual mass is \(r=(5-a)k+5-b\). It is feasible exactly when \(k\ge0\) and \(0\le r\le k\) for a positive pivot or \(0\le r\le1\) for a ghost pivot. A full-set endpoint can use a zero-residual pivot. These three rational linear inequalities specify a closed interval, possibly an isolated point or an unbounded interval.

Within the interval its cost is
\[
 e(T)k^2+e(T,J)k+e(J)+\big((5-a)k+5-b\big)
 \big(k\,|N(p)\cap T|+|N(p)\cap J|\big).
\]
The verifier classifies every full-set/pivot choice, collecting identical triples of integer coefficients within each domain type. This gives 6,850,640 policies and 13,628 domain-tagged quadratics. Each quadratic \(P\) must be at least the smaller of \(F(k)=5k^2+5k\) and \(H(k)=2k^2+2k+2\). First test \(P\ge F\) on its entire feasible interval, then \(P\ge H\) on the entire interval. In the 26 remaining cases, \(P\ge F\) on the feasible portion below \(1/2\) and \(P\ge H\) on the feasible portion above \(1/2\). This rational split proves domination of the minimum on the union. The split is solely part of the lower-bound proof; the two attainable quadratics meet at \(k=(\sqrt{33}-3)/6\).

The nonnegativity test evaluates the rational interval endpoints and the stationary point whenever a convex difference has its minimum inside the interval. For an unbounded interval it checks the leading coefficients as well. All evaluations are rational. When \(B=0\), the support is the balanced pentagon and the value is \(1/50\), the same as the displayed formula.

Run **python3 -S verify_two_fiber_formula.py**. The receipt records the feasible domain classes, multiplicities, decisions, complete-census digest, and hashes of the graph and verifier sources.
