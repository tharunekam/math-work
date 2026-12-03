# Uniform bounds for the number of clones in an optimal colour-cover extension

Write \(h(q)\) for the minimum order of a triangle-free graph with chromatic number \(q\), and \(f(n)\) for the maximum chromatic number of a triangle-free graph on at most \(n\) vertices. Let \(q\ge3\), choose **any** minimizing graph \(H\), and write \(N=h(q)\). For every vertex \(w\), the previously established exact colour-cover recurrence gives an optimal base \(F_w=H-N_H[w]\) of chromatic number \(q-1\), with

\[
 |V(F_w)|+\tau(F_w)+1=N,\qquad \tau(F_w)=d_H(w).
\]

There is an optimal base with \(\tau(F_w)\le(2\log16+o(1))N/q\) for **every** sufficiently large \(q\). In particular its cover costs \(O(h(q-1)/(q-1))\), using Mycielski's \(N\le2h(q-1)+1\). An induced subgraph with chromatic number \((1-o(1))q\) consists entirely of vertices yielding inexpensive optimal covers when the allowed constant tends to infinity. These conclusions concern the number of clones. A fixed jump would give a proportional excess in the order of the base even for the cheapest covers.

## A finite neighbourhood inequality

For any finite triangle-free \(q\)-chromatic graph \(G\) of order \(n\), any probability distribution \(p\) on its vertices, and any integer \(1\le t<q\),

\[
 h(q-t)\le\sum_{v\in V(G)}(1-p(N_G(v)))^t.                         \tag{1}
\]

Choose \(t\) vertices independently from \(p\), with repetitions allowed, and delete their open neighbourhoods. Each neighbourhood is independent. Their union has a proper colouring with at most \(t\) colours by assigning each of its vertices to the first neighbourhood containing it. The remainder must need at least \(q-t\) colours. Otherwise disjoint palettes would colour \(G\) with fewer than \(q\) colours. Its order is at least \(h(q-t)\), since vertex truncation in a graph requiring at least \(q-t\) colours reaches exactly \(q-t\). Each \(v\) survives with probability \((1-p(N_G(v)))^t\). Linearity of expectation proves (1).

For uniform \(p\), one obtains, with \(\delta=\delta(G)\),

\[
 h(q-t)\le n(1-\delta/n)^t,\qquad
 \delta\le n\left(1-(h(q-t)/n)^{1/t}\right)
 \le \frac{n}{t}\log\frac n{h(q-t)}.                              \tag{2}
\]

Apply (2) to \(H\) with \(t=\lfloor q/2\rfloor\). The primary-source bounds \((1/2-o(1))j^2\log j\le h(j)\le(2+o(1))j^2\log j\) give \(N/h(q-t)\le16+o(1)\). Choose a minimum-degree vertex to obtain the asserted optimal cover bound. More generally, \(t=\lfloor sq\rfloor\) gives the constant \(s^{-1}\log(4/(1-s)^2)\) for \(0<s<1\).

For every real \(d>0\), the proportion \(P\) of vertices of degree below \(d\) also satisfies

\[
 P\ge\frac{h(q-t)/n-\exp(-td/n)}{1-\exp(-td/n)}.                 \tag{3}
\]

Indeed the right-hand side of (1) is at most \(nP+n(1-P)e^{-td/n}\). For example, for \(H\), \(d=16N/q\) and \(t=\lfloor q/2\rfloor\), the lower limit of \(P\) is at least \((1/16-e^{-8})/(1-e^{-8})\).

## Chromatic number carried by the inexpensive apices

For a finite triangle-free graph \(G\) on \(n\ge1\) vertices, write \(U_d=\{v:d_G(v)\ge d\}\). For each integer \(t\ge1\) the same sampling argument gives

\[
 \chi(G[U_d])\le t+f\left(\left\lfloor |U_d|e^{-td/n}\right\rfloor\right),
 \quad f(0)=0.                                                       \tag{4}
\]

There is a choice of neighbourhoods leaving at most the indicated integer number of vertices of \(U_d\). The covered and uncovered subsets use disjoint palettes. Now fix \(C>1\), take \(G=H\), \(d=CN/q\) and \(t=\lceil 2q\log C/C\rceil\). The residual order is at most \(N/C^2\). The extremal chromatic bound \(f(m)\le(2+o(1))\sqrt{m/\log m}\), together with \(N\le(2+o(1))q^2\log q\) and \(\log N=(2+o(1))\log q\), gives

\[
 \limsup_{q\to\infty}\frac{\chi(H[U_{CN/q}])}{q}
 \le \min\left(1,\frac{2(1+\log C)}{C}\right).                   \tag{5}
\]

This bound is uniform over the minimizing graphs at each \(q\). For every \(g(q)\to\infty\), eventually \(U_{g(q)N/q}\subseteq U_{CN/q}\) for each fixed \(C\). Letting \(C\) grow after taking the upper limit shows that the high-degree vertices induce an \(o(q)\)-chromatic subgraph. Its complement thus has chromatic number \((1-o(1))q\). It has order at least \((1/4-o(1))N\) by the growth bounds. All its vertices yield optimal bases with cover cost below \(g(q)N/q\).

Molloy's maximum-degree colouring theorem further localizes those vertices. If \(a(q)\to0\) is positive, the vertices with \(d_H(v)\le a(q)q\log q\) induce a graph of chromatic number \(o(q)\). Indeed, for each fixed \(\eta>0\) its maximum degree is eventually at most \(\eta q\log q\). Monotonicity of the maximum chromatic number under a degree bound and Molloy's theorem give chromatic number at most \((\eta+o_\eta(1))q\). The result follows by sending \(\eta\) to zero. Hence the vertices with

\[
 a(q)q\log q<d_H(v)<g(q)N/q
\]

induce a graph of chromatic number \((1-o(1))q\). A fixed-constant version supplies a single optimal base of clone cost of order \(q\log q\) at every sufficiently large index. For example, the vertices with \(q\log q/4<d_H(v)<16N/q\) induce a graph with chromatic number at least \((1-1/4-(1+\log16)/8-o(1))q>0.27q\) eventually. This follows by (5), Molloy's theorem, and the sum bound for chromatic numbers of a vertex partition.

There is also an induced subgraph whose degrees *inside the subgraph* have the same order. For each fixed \(0<\eta<1\), there are constants \(0<a_\eta<b_\eta\) such that every sufficiently large minimum witness contains an induced \(J\) with
\[
 \chi(J)\ge(1-\eta)q,\qquad
 a_\eta q\log q\le\delta(J)\le\Delta(J)\le b_\eta q\log q .
\]
To see this, fix \(C\) so large that (5) colours the high-degree vertices with at most \(\eta q/2\) colours eventually. In their complement repeatedly remove a vertex having current degree below \(a q\log q\), until there is no such vertex. In the removal order every edge of the subgraph induced by the removed vertices is counted at its first endpoint, so that subgraph has at most \(m=\lceil a q\log q\,N\rceil\) edges. The edge bound in Davies–Illingworth, Theorem 1, colours a triangle-free graph with at most \(m\) edges using \(O(m^{1/3}/(\log m)^{2/3})\) colours. For each fixed \(a>0\), the growth envelope gives \(m\le (2a+o(1))q^3(\log q)^2\) and \(\log m=(3+o(1))\log q\). Hence the removed subgraph needs at most \((A a^{1/3}+o_a(1))q\) colours for an absolute \(A\). Choose \(a=a_\eta\) sufficiently small that this is at most \(\eta q/2\) eventually. Disjoint palettes give the desired lower bound on the chromatic number of the surviving \(J\), which ensures it is nonempty. Its minimum degree follows from the stopping rule, and its maximum degree is at most \(CN/q\le (2C+o(1))q\log q\). Every vertex of \(J\) remains an inexpensive optimal apex in the original \(H\).

## What a fixed jump would imply

Fix \(\varepsilon>0\). If \(N>(1+\varepsilon)h(q-1)\), then for each fixed \(C\) and each \(w\) with \(d_H(w)<CN/q\), the exact recurrence forces

\[
 |V(F_w)|-h(q-1)>\varepsilon h(q-1)-1-CN/q.
\]

In contrast, *every* triangle-free \((q-1)\)-chromatic graph \(F\) of order at most \((1+\varepsilon/2)h(q-1)\) satisfies \(\tau(F)>\varepsilon h(q-1)/2-1\), since its colour-cover extension of order \(|V(F)|+\tau(F)+1\) must have order at least \(N\). Thus a fixed jump would entail a uniform separation between near-minimum bases requiring a linear number of clones and a large chromatic family of optimal apices yielding bases requiring only \(O(N/q)\) clones. The argument proves no means to transfer the latter cover to a base of order \((1+o(1))h(q-1)\). That simultaneous bound would prove the desired ratio.

## Sources and scope

Davies and Illingworth, *The χ-Ramsey problem for triangle-free graphs*, Theorem 1, give the bound on \(f\) used in (5) and the lower bound on \(h\) by inversion. Hefty, Horn, King and Pfender, *Improving R(3,k) in just two bites*, Theorem 1.3, construct triangle-free graphs with small independent sets and give the upper bound on \(h\) by inversion. The earlier growth note contains the inversion details. Molloy's Theorem 1 bounds the list chromatic number, hence also the ordinary chromatic number, in terms of maximum degree. These new arguments are ordinary mathematics. [Davies–Illingworth](https://arxiv.org/abs/2107.12288) · [Hefty–Horn–King–Pfender](https://arxiv.org/abs/2510.19718) · [Molloy](https://arxiv.org/abs/1701.09133)
