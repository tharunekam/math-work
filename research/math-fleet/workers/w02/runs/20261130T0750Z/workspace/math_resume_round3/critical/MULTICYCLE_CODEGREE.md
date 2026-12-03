# Necessary local codegrees for simultaneous compression at low-degree five-cycles

Suppose \(G\) is triangle-free and vertex-critical of chromatic number \(k\ge3\). Let \(D\) be the union of \(r\ge2\) pairwise anticomplete induced five-cycles. Write \(t=5r\), \(d(v)=|N(v)|\), and let
\[
 \lambda_D=\max_{d\in D,\ w\in V(G)\setminus\{d\}} |N(d)\cap N(w)|.
\]
This maximum measures common neighbors only for pairs with a cycle vertex as one member. Let \(S_1\) be the set of exterior vertices with exactly one cycle neighbor, \(Z\) those with at least two, and \(b_{11}=|E(G[S_1])|\). Then
\[
 |Z|\le \lambda_D\binom t2,\qquad
 2b_{11}\le (t-1)\lambda_D |S_1|
 \le (t-1)\lambda_D\sum_{v\in D}d(v).
\]
Count pairs consisting of a host in \(Z\) and an unordered pair of its distinct terminal neighbors. Each such host is counted at least once. Each pair has at most \(\lambda_D\) common neighbors, giving the first bound. If \(x\in S_1\) attaches to \(d_i\), its neighbors in \(S_1\) must attach to some \(d_j\ne d_i\), since \(N(d_i)\) is independent. A neighbor attached to \(d_j\) belongs to \(N(x)\cap N(d_j)\), with at most \(\lambda_D\) choices for each \(j\). Summation gives the edge bound.

Fix any \((k-1)\)-palette coloring of \(G-D\), available by vertex-criticality, and let \(s\) be the number of its colors seen on \(Z\). If the full compressed graph needs at least \(k+1\) colors, then
\[
 \binom{k-1-s}{2}\le b_{11}.
\]
Indeed, choose two colors unseen on \(Z\). If no type-1–type-1 edge joins their classes, reserve those two colors and a fresh color for \(D\) and those two classes. Use the original colors for the fixed vertices of the two classes. Give each five-cycle any proper coloring from the reserved palette. The positive hosts belonging to either selected class all have one cycle neighbor. Each of their representatives sees at most one reserved color on its fixed neighbors, since those neighbors of the selected colors must belong to the opposite class, and it sees one reserved color on its single cycle contact. No two of the selected positive hosts are adjacent. A free reserved color therefore suffices for every such representative. All other representatives retain their host colors outside the reserved palette. This would be a \(k\)-coloring. Distinct pairs of colors require distinct edges, as asserted. The proof also works for any subgroup of the full cycle permutation and dihedral group.

In particular suppose \(n=h(k)\) and the selected cycles have degrees at most \(16n/k\) at every one of their vertices. There is an absolute constant \(c>0\) such that for every sufficiently large \(k\), every successful such compression has
\[
 \lambda_D \ \ge\ c\,\frac{k}{r^2\log k}.
\]
If \(s\ge(k-1)/2\), the bound \(s\le |Z|\le\lambda_D\binom t2\) gives the stronger order \(k/r^2\). Otherwise \(k-1-s>(k-1)/2\), so \(\binom{k-1-s}{2}\ge c_0 k^2\) for an absolute \(c_0>0\) and large \(k\). The bound on \(b_{11}\), the degree condition, and \(h(k)=O(k^2\log k)\) give
\[
 c_0 k^2 \ \le\ b_{11}
 \ \le\ 8t(t-1)\lambda_D\,h(k)/k
 \ \le\ C r^2\lambda_D k\log k
\]
with absolute \(C\). In the sublinear order budget \(r=O(\log k)\), a successful graph therefore requires \(\lambda_D=\Omega(k/\log^3 k)\). This applies uniformly over all the low-degree choices and imposes no maximum-degree condition on exterior hosts, including those of \(Z\).

If no four-cycle of \(G\) meets \(D\), then \(\lambda_D\le1\). Indeed, distinct common neighbors of \(d,w\) give the four-cycle \(d,a,w,b,d\). Consequently no full simultaneous compression of such low-degree choices in the stated logarithmic range increases the chromatic number for sufficiently large \(k\). The possibility of finding successful choices with sufficiently large local codegrees on a near-minimum base remains open.
