# Penalizing the difference between empty and opposite squares

Let \(n\ge2\). For a square-free subgraph \(G\) of \(Q_n\) put \(p=e(G)/(n2^{n-1})\). Let \(s\) be the fraction of coordinate squares with no edges minus the fraction with exactly two opposite edges. Write \(Y(x)=2d_G(x)/n-1\) at a uniformly random vertex and \(R=\mathbb E Y^2\). The canonical signed square count yields the exact identity
\[
s=\frac{nR-1}{n-1},\qquad \mathbb EY=2p-1.
\]
Indeed, \(\sum_x(2d_G(x)-n)^2=n2^n+8(N_0-N_{\parallel})\) by summing the adjacent edge-sign products at the four corners of each square. There are \(n(n-1)2^{n-3}\) geometric squares. In particular \(s\ge(n(2p-1)^2-1)/(n-1)\). For an \(r\)-regular graph this inequality is an equality. The regular paired examples in *paired_star_obstruction.md* have \(s=(4-n)/(n(n-1))\) while their empty-square fraction tends to \(1/8\) for equal growing blocks.

## A nested two-dimensional optimization problem

Let \(K_n\) be the convex hull of the finitely many points \((p,s)\). For a uniform coordinate facet of a fixed graph in dimension \(n+1\), each ambient edge has the same sampling probability, and likewise each ambient square. The expected two normalized counts are exactly \((p,s)\). Restriction preserves square-freeness, so \(K_{n+1}\subseteq K_n\). Define \(K=\bigcap_{n\ge2}K_n\). The maximum of any fixed linear functional on \(K\) is the limit of its maxima on \(K_n\), by nested compactness. In particular \(p_*=\max_K p\) is the unrestricted asymptotic edge density.

Every point in \(K\) satisfies \(s\ge(2p-1)^2\), by convexity of the finite quadratic lower bound and passage to the limit. The point \((1/2,0)\) belongs to \(K\). For each \(n\), take a square-free alternating-layer graph meeting every square and having density at least \(1/2\), as in the checked *AlternatingLayers.lean*. It has \(s\le0\), hence \(-1/(n-1)\le s\le0\) and \(|2p-1|\le1/\sqrt n\). Its limit belongs to every closed \(K_m\). Consequently \((1/2,0)\) is the only point of \(K\) with \(s=0\).

For \(\lambda\ge0\) let \(L_n(\lambda)=\max_{K_n}(p-\lambda s)\) and \(L(\lambda)=\max_K(p-\lambda s)\). The maxima can be found on actual graphs in finite dimensions. Completing the square in \(u=2p-1\) gives, for \(\lambda>0\),
\[
 \tfrac12\le L_n(\lambda)\le\tfrac12+\frac{n-1}{16\lambda n}+\frac{\lambda}{n-1},
 \qquad
 \tfrac12\le L(\lambda)\le\tfrac12+\frac1{16\lambda}.
\]
The lower bound is witnessed by the alternating-layer graph. Thus \(L_n(\lambda_n)\to1/2\) unconditionally whenever \(\lambda_n\to\infty\) and \(\lambda_n/n\to0\). For example \(\lambda_n=(n-1)/(4\sqrt n)\) gives \(L_n(\lambda_n)\le1/2+1/(2\sqrt n)\).

At every positive price, every finite maximizing graph satisfies
\[
 \sqrt{\mathbb E(2d_G/n-1)^2}\ \le\ \frac{n-1}{2\lambda n}+\frac1{\sqrt n}.
\]
Indeed \(p-\lambda s\ge1/2\) gives \(R\le 1/n+c\,\mathbb EY\le1/n+c\sqrt R\), where \(c=(n-1)/(2\lambda n)\). The displayed upper bound follows by solving the quadratic. Whenever both the dimension and price tend to infinity, this yields square-free graphs with controlled degree deviations on all but a vanishing fraction of their vertices, as well as a specific optimization problem generating them. What remains is to control the loss of ordinary edge density against unrestricted extremizers.

## Realizing the limiting set by individual graphs in every dimension

Every point \(z\in K\) is the limit of points of individual graphs, with a graph in every sufficiently large dimension. Given \(N\), take \(k=\lceil\log_2 N\rceil\) and \(n=N-k\). Since \(z\in K_n\), Carathéodory's theorem in the plane writes \(z\) as a mixture of at most three \(n\)-cube graph points. Round the first two weights down to multiples of \(2^{-k}\) and assign the remainder to the third, making the total absolute weight change at most \(4\cdot2^{-k}\). Put these graphs in the \(2^k\) disjoint \(n\)-cube layers of \(Q_N\) with their rounded multiplicities. Omit all edges in the \(k\) new directions. A square using any new direction has missing edges, so the result is square-free.

The new edge density is \(n/N\) times the rounded average. The proportion of square directions wholly within the old axes is \(\binom n2/\binom N2\). Each remaining signed square score lies in \([-1,1]\). Both coordinates consequently differ from those of \(z\) by at most
\[
4\cdot2^{-k}+2\left(1-\frac{n(n-1)}{N(N-1)}\right)+\frac{k}{N},
\]
which tends to zero. Conversely any limit of points of individual graphs belongs to \(K\) by nesting and closedness. This identifies the limiting feasible set without a persistent random choice of graph.

For \(z=(p_*,s)\) on the top face, the realizing graphs may also be taken inclusion-maximal. Greedily add edges while preserving square-freeness. The additional normalized edge mass is at most \(\max_{K_N}p-p(G_N)=o(1)\). One added edge affects \(N-1\) squares, changing each signed score by at most one, so the change in normalized \(s\) is at most four times the additional normalized edge mass. In particular the smallest top-face imbalance \(s_0\) is attained as the limit of actual saturated, near-optimal graphs in every sufficiently large dimension, even though each individual graph may fall short of the exact maximum. If \(|p-p_*|\to0\), no asymptotic signed imbalance smaller than \(s_0\) is possible.

## An equivalent derivative at zero

The convex function \(L\) is nonincreasing and tends to \(1/2\). Write \(\delta=p_*-1/2\), and let \(s_0\) be the smallest \(s\) among all points of \(K\) attaining \(p_*\). Then
\[
 L'_+(0)=-s_0\le-4\delta^2 .
\]
For the lower derivative bound use the point \((p_*,s_0)\). If \((p_\lambda,s_\lambda)\) is a maximizer at \(\lambda>0\), then \(p_\lambda\le p_*\), \(s_\lambda\le s_0\), and \(p_\lambda\to p_*\) as \(\lambda\downarrow0\), since \(|s_\lambda|\le1\). Every cluster point belongs to the maximizing face and has \(s=s_0\). The slopes are squeezed between \(-s_0\) and \(-s_\lambda\). The quadratic inequality on \(K\) gives the final estimate.

The exact Erdős conjecture is therefore equivalent to \(L'_+(0)=0\), and also to \(L(\lambda)=1/2\) for every \(\lambda\ge0\). If \(\delta=0\), the point \((1/2,0)\) maximizes all those functionals. Conversely a zero right derivative forces \(\delta=0\). Differentiation here is after taking the limit in dimension for fixed price. The explicit large-price upper bound alone leaves the value at price zero open.

*CofinalBalance.lean* in the worker's bridges directory gives the corresponding canonical Lean statements for the exact integer signed moment, the regular case, and an equivalence between the upstream target and the following condition. For each precision there are arbitrarily high dimensions with an edge-near-optimal square-free graph for which the difference of the two counts is small from above. The two counts can both be large. The staged file is pending a pinned Lean verdict. The convex-hull and derivative arguments above are written mathematics. *signed_square_prices.py* independently checks the raw identity by geometric face counting, the entire price envelope in dimension three, and the named finite catalogues.

The exact \(Q_3\) replay gives \(L_3(\lambda)=\max(3/4,\;2/3+\lambda/3)\). All 544 catalogued \(304\)-edge graphs in \(Q_7\) have \(s=0\). Of the 100 nonisometric \(682\)-edge graphs explored in \(Q_8\), 97 have zero signed imbalance, two have \(s=-1/1792\), and one has \(s=-1/896\). Those are statistics of the named lists.
