# Exact finite vacancy prices and the covered-square equality case

For a square-free spanning edge set of \(Q_n\), write \(p\) for edge density, \(v\) for the fraction of geometric squares with no edges, and \(o\) for the fraction with exactly two opposite edges. A covered graph has \(v=0\). Let \(V_n(\lambda)=\max_G(p-\lambda v)\), with the maximum over all square-free graphs, including graphs that have empty faces.

## Exact prices in two infinite sets of dimensions

If \(n=4^j\), \(j\ge1\), then
\[
 V_n(\lambda)=\frac12+\frac1{2\sqrt n}
 \qquad\left(\lambda\ge\frac{\sqrt n-1}{4}\right).
\]
If \(n=t^2+1\), \(t\ge1\), then
\[
 V_n(\lambda)=\frac12+\frac{t}{2n}
 \qquad\left(\lambda\ge\frac t4\right).
\]
These formulas use geometric vacancy. For *VacancyPrice.lean* multiply the price threshold by \(n/(n-1)\), since that module multiplies vacancy by \((n-1)/n\).

To prove the upper bounds, put \(D(x)=2d_G(x)-n\). The signed-square identity is \(\mathbb E D^2=n+n(n-1)(v-o)\), and \(\mathbb E D=n(2p-1)\). For any positive integer \(r\) of opposite parity to \(n\), the integer \(D-r\) is odd. Thus \(\mathbb E(D-r)^2\ge1\), which gives
\[
 p\le \tfrac12+\frac{n+r^2-1}{4rn}+\frac{n-1}{4r}(v-o).
\]
This is Wang's Proposition 6.1 expressed for the retained class. For \(n=4^j\) use \(r=\sqrt n+1\). For \(n=t^2+1\) use \(r=t\). Since \(v,o\ge0\), each bound persists for all larger vacancy prices. For attainment in the first case use the regular odd-square construction below. In the second case Wang's Theorem 1.1 supplies a fully frustrated signing with mean signed degree \(t\). Retaining its positive edges gives a covered square-free graph at the displayed density. [Wang, Theorem 1.1 and Proposition 6.1](https://arxiv.org/abs/2611.14906)

In particular no estimate of the form \(V_n(\lambda_n)\le1/2+o(n^{-1/2})\) can hold in all dimensions, regardless of the chosen prices. The examples have exactly zero vacancy. Their positive surplus tends to zero, leaving the asymptotic density problem open.

## Stability of all sufficiently high-price optimizers

Let \(\lambda_0=(n-1)/(4\sqrt n)\). Completing the signed-degree square at \(\sqrt n\) gives an exact identity for every individual graph,
\[
 \tfrac12+\tfrac1{2\sqrt n}-(p-\lambda v)=
 \frac{\mathbb E(D-\sqrt n)^2}{4n\sqrt n}+\lambda_0 o+(\lambda-\lambda_0)v.
\]
When \(\lambda\ge\lambda_0\) every term on the right is nonnegative. Wang's all-dimension covered construction, summarized in §6 as \(B_n=(n+\sqrt n+O(n^{-1/2}))2^{n-2}\), supplies a graph of price at least \(1/2+1/(2\sqrt n)-O(n^{-3/2})\) at *every* price. Consequently all maximizing graphs at prices \(\lambda\ge\lambda_0\), uniformly in dimension and price, have
\[
 V_n(\lambda)=\tfrac12+\tfrac1{2\sqrt n}+O(n^{-3/2}),\qquad
 \mathbb E(D-\sqrt n)^2=O(1),\qquad o=O(n^{-2}).
\]
At prices \(\lambda\ge(1+\eta)\lambda_0\) for fixed \(\eta>0\), they also have \(v=O_\eta(n^{-2})\) and \(p=1/2+1/(2\sqrt n)+O_\eta(n^{-3/2})\). For the density upper bound use the displayed identity at \(\lambda_0\), which gives \(p\le1/2+1/(2\sqrt n)+\lambda_0v\); for the lower bound use \(p\ge V_n(\lambda)\). Even at the threshold \(\lambda_0\), Cauchy–Schwarz gives \(|\mathbb E D-\sqrt n|=O(1)\) and hence \(v=(p-V_n(\lambda_0))/\lambda_0=O(n^{-3/2})\). This describes all maximizers, including possible ties. [Wang, §6](https://arxiv.org/abs/2611.14906)

## Directional certificate and equality

For a covered square-free graph, let \(X_i(x)\in\{-1,1\}\) be the edge sign in direction \(i\) at \(x\), positive for a retained edge. Write \(m_i=\mathbb E_x X_i(x)\). On each \((i,j)\)-square with edge signs \(a,b,c,d\) in cyclic order, the sum of the four products at its corners is \((a+c)(b+d)\). For a covered square-free graph this is either zero or minus four. Hence \(\mathbb E X_iX_j\le0\) for \(i\ne j\). For any nonnegative weights \(w_i\),
\[
 \left(\sum_i w_i m_i\right)^2
 \le \mathbb E\left(\sum_i w_i X_i\right)^2\le\sum_i w_i^2 .
\]
Choosing \(w_i=(m_i)_+\) yields \(\sum_i(m_i)_+^2\le1\). In integer terms, if row \(i\) has \(e_i\) edges, this says \(\sum_i(e_i-2^{n-2})_+^2\le 4^{n-2}\) for \(n\ge2\).

It follows that the average signed degree \(\sum_i m_i\) is at most \(\sqrt n\), which is Bialostocki's covered-square bound. Equality in the two Cauchy–Schwarz estimates forces every \(m_i=1/\sqrt n\). Moreover, \(\mathbb E D^2\le n\) and \(\mathbb ED=\sqrt n\) force \(D(x)=\sqrt n\) at every vertex. Thus \(t=\sqrt n\) is an integer. In a single coordinate direction the \(2^{n-1}\) distinct edge signs sum to \(2^{n-1}/t\). This is integral, so \(t\) divides a power of two and \(n\) is a power of four. The construction below proves sufficiency. For \(n=1\) the one-edge graph attains the same formula.

Brass, Harborth and Nienborg proved attainment at powers of four. Wang's Proposition 5.4 treats necessity and a stronger quantitative gap for the fully frustrated class, in which every square has an odd number of edges. The argument above also allows squares with two adjacent edges. [Brass, Harborth and Nienborg, 1995](https://doi.org/10.1002/jgt.3190190104) · [Wang, §§5–6 and references to Bialostocki and Laplante et al.](https://arxiv.org/abs/2611.14906)

## An explicit product and a fixed-edge-count consequence

Given two odd-square signings on \(Q_a\) and \(Q_b\), partition \(ab\) input bits into blocks \(x_1,\ldots,x_a\) of size \(b\) and let \(y_i\) be the parity of \(x_i\). For direction \(j\) of block \(i\) assign the sign
\[
 X_{ij}(x)=X^{\rm outer}_i(y)X^{\rm inner}_j(x_i).
\]
This defines undirected edges since each factor is invariant under its own coordinate flip. On a within-block square the outer sign is constant, and the product of its four copies is one. The four inner signs have product minus one. On a cross-block square the inner factors cancel in parallel pairs, and the four outer signs have product minus one. Every square is odd. If the two original signed degrees are constant \(u,w\), then the product signed degree is the constant \(uw\), by summing within each block first. Start with the cubic four-cube mask \(\mathtt{e7dbe77e}\) from *fixed_edge_balance.md*. It has signed degree two and three edges on every square. Iterating gives dimension \(4^j\) and signed degree \(2^j\).

A consequence in the unrestricted fixed-edge-count problem is that the integer lower bound on signed imbalance in *fixed_edge_balance.md* is sharp up to mean degree \((n+\sqrt{k})/2\) in every \(n\ge4\), where \(k\) is the largest power of four at most \(n\). Indeed, start with the regular \(k\)-cube signing and lift by pairs of dimensions, gaining one ordinary degree per lift. Its perfect-matching factorization covers all lower edge counts. For an odd number of extra dimensions use the last one to put a rung at each old vertex of even Hamming parity between two identical copies. Every mixed face contains a single rung. The added rungs form a matching, and adding any subset of them fills all remaining edge counts through the stated mean.

Wang's near-square construction gives a stronger range for large \(n\). Take any positive \(r\) such that \(k=r^2+1\le n-2\) and \(n-k\) is even. His Theorem 1.1 and its equality condition give an odd-square \(Q_k\) signing with signed degrees \(r-1,r+1\) and mean \(r\). The ordinary degrees are consecutive integers. After one two-axis lift the vertices of higher degree are perfectly matched among themselves by the new edges above the old high vertices. Deleting those edges gives a regular spanning core; adding them back one at a time fills the interval above the core. Further lifts preserve this representation. Thus every edge count of mean degree at most \((n+r)/2\) attains its exact signed lower bound. Choosing the largest \(r\le\sqrt{n-3}\) of parity opposite to \(n\) reaches mean degree \(n/2+\sqrt n/2-O(1)\). [Wang, Theorem 1.1 and Lemma 3.1](https://arxiv.org/abs/2611.14906)

Run `python3 -B covered_square_prices.py` for the independent replay. It checks the parity inequalities on every square-free three-cube and the directional inequality on every covered one. Its sixteen-cube test checks the complete constructed edge set, its degree at every vertex, each direction's edge count and all 1,966,080 coordinate squares.
