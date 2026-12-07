# Matching almost every prime between \(x/10\) and \(x/5\)

For the fixed allowed primes \(P=\{p:p\bmod5\in\{2,3\}\}\), one has
\[
 \liminf_{x\to\infty}Y_P(x)/x\ \geq\ 11/25.
\]
The [second-moment argument for three-row replacements](FiveSwitch.md) already yields \(30667/72700\). Restricting its prime triples to a thin diagonal strip allows almost every prime in an inner interval to take part in a disjoint replacement. The proof uses the same unconditional Green–Tao prime-forms theorem and the Aharoni–Haxell theorem on disjoint representatives. These analytic and graph-theoretic inputs are paper-level here. [Green–Tao, Corollary 1.7](https://arxiv.org/pdf/math/0606088) · [Aharoni–Haxell, *Hall's theorem for hypergraphs*, Corollary 1.2](https://onlinelibrary.wiley.com/doi/10.1002/1097-0118%28200010%2935%3A2%3C83%3A%3AAID-JGT2%3E3.0.CO%3B2-V)

Fix \(0<\epsilon<1/10\), take \(0<2\tau<1/10-\epsilon\), and set \(a=1/10+\tau,\ b=1/5-\tau,\ h=\tau\). Write \(L=\log x\). Use the primes \(p\in P\cap(ax,bx)\) and exactly those triples with \(q+r=10p\), \(q\equiv2,\ r\equiv3\bmod5\), and \(|q-5p|<hx\). Both \(q,r\) then lie between \(x/2\) and \(x\). The range separates them from \(p\), and their residues separate their two roles.

In normalized variables the width of the allowed \(q\) interval at fixed \(t=p/x\) is \(l_p(t)=2h\) for \(a<t<b\). At fixed \(u=q/x\) or \(u=r/x\), the allowed \(p/x\) interval is \((a,b)\cap((u-h)/5,(u+h)/5)\), of length \(l_q(u)=l_r(u)\leq2h/5\). All these functions are bounded and piecewise linear (allowing endpoint jumps). Write
\[
 K=2C_3/25,\qquad \rho_p=1/2,\quad \rho_q=\rho_r=1/4,
\]
where \(C_3\) is the edge singular factor from FiveSwitch.md and the \(\rho\)'s are the role densities among primes.

## Degree concentration

For each role \(i\), the count of its candidate primes with bounded Riemann-integrable weight \(w(v/x)\) is asymptotic to \(\rho_i(x/L)\int w\), interpreted with additive \(o(x/L)\) if the integral is zero. The first incidence moment with the same weight is
\[
 \sum_v w(v/x)d_v=K(x^2/L^3)\int w(u)l_i(u)\,du+o(x^2/L^3).
\]
For indicator weights on subintervals these are PNT in fixed progressions and Green–Tao on convex regions intersected with a slab. Finite upper and lower step sums give the bounded piecewise-linear weights used next. All limits here are for the fixed \(\tau,h\), before shrinking \(\tau\).

The ordered-pair counts in FiveSwitch.md, on this new convex domain, give
\[
 \sum_v d_v^2=(K^2/\rho_i)(x^3/L^5)\int l_i(u)^2du+o(x^3/L^5).
\]
Indeed the coefficient is \(2C_5/125\) for shared \(p\) and \(4C_5/125\) for each of shared \(q,r\); the previously computed \(C_3^2/C_5=5/4\) gives the stated equalities. Set
\[
 \mu_i(v)=\frac K{\rho_i}\frac{x}{L^2}l_i(v/x).
\]
Expand the square \(\sum_v(d_v-\mu_i(v))^2\). Its three leading coefficients cancel by the preceding unweighted second moment, the first moment weighted by \(l_i\), and the prime count weighted by \(l_i^2\). The result is \(o(x^3/L^5)\).

In the \(p\) role the prediction \(\mu_p\) equals the constant \(D=4Kh\,x/L^2\). For \(q,r\), it is at most \(2D/5\). There are \(o(x/L)\) recipients in either role with degree exceeding \(0.43D\), by the square estimate. The total degrees at such vertices are \(o(x^2/L^3)\), by Cauchy–Schwarz and the full second moment. Delete those vertices. The resulting loss of incidences at all \(p\)'s combined is \(o(x^2/L^3)\). At most \(o(x/L)\) payers lose more than \(0.05D\), and only \(o(x/L)\) started below \(0.95D\). Delete both exceptional payer sets. In the remaining hypergraph every payer has degree at least \(0.90D\), and every recipient has degree at most \(0.43D\).

## Disjoint representatives

For each remaining \(p\), let \(G_p\) be the bipartite graph on the \(q,r\) primes with its allowed pairs \((q,r)\). Each edge determines its unique index \(p=(q+r)/10\). For any nonempty subset \(A\) of the remaining \(p\)'s, the union of their graphs has at least \(0.90D|A|\) edges and maximum degree at most \(0.43D\). By König's edge-coloring theorem for bipartite graphs it contains a matching of size at least \((0.90/0.43)|A|>2(|A|-1)\). Aharoni–Haxell's disjoint-representatives theorem for a family of 2-uniform graphs therefore chooses one edge for every remaining \(p\), with all chosen recipients disjoint. This application uses the condition for every subfamily after deleting the exceptional vertices. [Exact statement of Aharoni–Haxell's Corollary 1.2 as Theorem 2.9](https://www.sciencedirect.com/science/article/pii/S0195669819301003)

The resulting number of disjoint switches is \(((b-a)/2+o(1))x/L\). Since \(b-a=1/10-2\tau>\epsilon\), it exceeds the \((\epsilon/2+o(1))x/L\) possible external prime holes. Keep the \(2,3,7\) rows and apply the simultaneous replacements to \(5(j-N)+2\), \(N=\lfloor ((1+\epsilon)x-2)/5\rfloor\), as in FiveSwitch.md. The integer cofactors of a switched prime have size less than 11, so the small-row protection applies without alteration. This yields \(Y_P(x)\geq (2/5)(1+\epsilon)x+O(1)\) for every fixed \(\epsilon<1/10\). The supremum of these slopes is \(11/25\). No assertion of a matching upper bound or of a full solution to Erdős 687(i) follows.
