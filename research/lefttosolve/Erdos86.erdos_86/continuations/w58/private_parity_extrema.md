# Exact extrema for rows with one or two private parity measurements

A row of \(Q_n\) has rank at most \(r\) here if its indicator at the \(2^{n-1}\) sites is a Boolean function of at most \(r\) binary linear parities. The parities and Boolean function can differ between axes. Write \(p_i\) for the fraction retained in row \(i\).

## Complete rank-two density vectors

For \(n\ge3\), a vector is realized by a square-free graph of row rank at most two if and only if it belongs to one of the following two sets.

* Its entries are in \(\{0,1/4,1/2,3/4\}\), and at most four entries are \(3/4\).
* One entry is \(1\), and every other entry is in \(\{0,1/4,1/2\}\).

Indeed a rank-two row has a multiple of one quarter as its density. In every pair of directions \(i,j\) the mean number of retained edges on the square is \(2(p_i+p_j)\le3\). A full row therefore precludes any other row above half. If \(I\) consists of \(h\ge2\) directions of density \(3/4\), equality holds for each pair from \(I\), so every square in every such direction pair has exactly three retained edges. At a uniform vertex let \(X_i\in\{-1,1\}\) indicate retention with sign \(+1\). On each three-edge square two corners have \(X_iX_j=1\) and two have \(X_iX_j=-1\). Hence the distinct \(X_i,X_j\) have zero product mean, and
\[
 (h/2)^2=\left(\mathbb E\sum_{i\in I}X_i\right)^2
       \le\mathbb E\left(\sum_{i\in I}X_i\right)^2=h.
\]
This bound of four applies to arbitrary square-free graphs when the selected directional densities are at least three quarters.

In \(Q_4\) use the retained mask **e7dbe77e** with axis-major ordering and, within each axis, the other coordinate bits in their usual increasing binary order. Its four omitted site pairs have indices respectively \(\{0,7\},\{3,4\},\{2,5\},\{3,4\}\). Each is an antipodal pair, an affine codimension-two coset. Each geometric square has one omitted edge, verified directly from these lists. In \(Q_3\) the omitted mask **841** omits one edge in each axis and also exactly one on every square. Thus all four or three rows, respectively, have density \(3/4\). For \(n>4\) copy the four-axis seed across the remaining bits. Place any desired \(3/4\) rows among the seed axes by relabeling.

Each other row can be overwritten with an arbitrary required low-density row. For density \(1/2\) use the parity of all transverse bits. Its value flips in every transverse direction. For density \(1/4\) require that parity and one transverse bit to equal prescribed values. Those linear forms are independent for \(n\ge3\). Density zero uses the empty row. Any square involving an overwritten row still has a missing parallel edge, so all the replacements are compatible. With a prescribed full row use this same construction on every other axis. This proves sufficiency.

For nonnegative directional weights \(w_i\) put them in decreasing order \(w_{(1)}\ge\cdots\ge w_{(n)}\). The exact support function for \(n\ge3\) is therefore
\[
 \max_G\sum_i w_i p_i
 =\frac12\sum_iw_i+
   \max\left\{\frac12w_{(1)},\frac14\sum_{\ell=1}^{\min(n,4)}w_{(\ell)}\right\}.
\]
For signed weights, setting negative-weight rows empty gives the formula with their positive parts. In particular the uniform maximum density is \(3/4\) for \(n=3\), and \(1/2+1/n\) for \(n\ge4\). For \(n=2\), the site domain has size two and the only requirement is that both rows are not full. In \(n=1\) either value is allowed.

## Rank one and finite stabilization at any fixed rank

With rank at most one and \(n\ge2\), the complete profiles have entries in \(\{0,1/2,1\}\) with at most one full row. Every such profile is attained by the same parity construction. Its maximum density is \(1/2+1/(2n)\). For rank zero the rows are constant and at most one can be nonempty, so the maximum is \(1/n\).

For each fixed \(r\ge1\), put \(\gamma=2^{-r}\) and let \(L_r=\lceil(1+4/\gamma^2)(16/\gamma^2)^r 2^{r(r+1)/2}\rceil\). The finite individual-sketch theorem in the row translation entropy note gives fewer than \(L_r\) positive-surplus directions in any square-free graph of rank at most \(r\). Every directional density is a multiple of \(2^{-r}\), so every row above half qualifies for its bias threshold. Given nonnegative weights, retaining just the positive-surplus axes and restricting to one parallel face in these axes can only improve their weighted surplus for some fixing of the other bits, by averaging. Their rank bound is preserved by the restriction. Conversely, any graph on these coordinates extends to higher dimensions by copying old rows and giving every new direction its transverse parity row. For \(n\ge2\) this adds zero directional surplus.

Consequently the optimal weighted surplus is attained by a core on at most \(L_r\) axes with all remaining rows at half density. For uniform weights there is a computable dyadic constant \(C_r\) such that the exact maximum is \(1/2+C_r/n\) for all \(n\ge L_r\). One may compute \(C_r\) by maximizing the sum of row surpluses among all square-free rank-\(r\) graphs in dimensions \(1,\ldots,L_r\). This is a finite characterization and gives \(C_1=1/2\) and \(C_2=1\). Its general computational bound is large.

The exhaustive rank-two check counts 2,902 square-free graphs and 91 different row-density vectors in \(Q_3\), and 8,170,285 square-free graphs and 364 vectors in \(Q_4\). It also constructs all predicted vectors in dimensions three through five and checks the extension through dimension twelve.
