# Pair padding preserves centered degrees at every vertex

Write \(D_H(x)=2\deg_H(x)-n\) on the binary \(n\)-cube, and let
\(\delta(H)=\mathbb E D_H/(2n)\) denote its surplus over edge density one half.
Use normalized rooted counts \(v(H)=8V(H)/(2^n n^2)\) and
\(o(H)=8O(H)/(2^n n^2)\), where \(V,O\) count geometric empty and opposite-only squares.
The normalization assigns zero to a diagonal pair of directions. Throughout, graphs are spanning and square-free.

## Construction with arbitrary old layers

Fix \(N=n+2k\), with \(n\ge1\). For each string \(y\) of the new bits put any old graph \(H_y\) on the layer \(Q_n\times\{y\}\). Partition the new coordinates into ordered pairs. In each pair insert edges in its first direction exactly when the parity of all bits outside the pair is even. Insert edges in its second direction exactly when that parity is odd. The two endpoints of a new edge agree on its status.

Every vertex has exactly one incident edge from each new pair. The number of incident old edges is its degree in its own layer. A square using both axes of one new pair has two opposite edges. A square meeting a new pair in just one direction has exactly one edge in that direction, since changing the transverse bit reverses the parity outside the pair. Only the old squares can be empty or full. Consequently the graph \(P\) is square-free, and at every vertex
\[
  D_P(x,y)=D_{H_y}(x).
\]
In particular the law of the unnormalized centered degree is precisely the equal-weight mixture of the old laws. With overbars denoting averages over the \(2^{2k}\) layers, the formulas are
\[
 \delta(P)=\frac nN\overline\delta,\qquad
 v(P)=\frac{n^2}{N^2}\overline v,\qquad
 o(P)=\frac{n^2}{N^2}\overline o+\frac{N-n}{N^2}.
\]
Indeed there are \(k2^{N-2}\) within-pair squares, all opposite-only, and the other new squares have a single edge in at least one parallel pair. This computation applies to arbitrary dependence of the old graph on the new bits. For \(k=0\) the additional opposite count is zero. The two-axis lift in *fixed_edge_balance.md* supplied the matching construction for balanced degree intervals. The present argument applies to arbitrary original degree profiles and records the exact defect counts.

## A deterministic cofinal price bound

Take every old layer to be the same graph. Suppose graphs in increasing dimensions have a limiting positive surplus \(a\) and normalized vacancy \(b\). For any \(0<t\le1\), choose \(N\ge n\) of the same parity as \(n\) and \(n/N\to t\). The new graphs have limiting surplus \(ta\), vacancy \(t^2b\), and \(\max |D_P|/N\le n/N\). For any finite \(\lambda\ge0\) and any prescribed \(\eta>0\), choose \(t<\min(1,\eta)\) with \(ta-\lambda t^2b>0\). This proves the following equivalent form of Erdős 86. It suffices to show for one fixed \(\eta>0\) and one finite \(\lambda\ge0\) that
\[
 \delta(G)\le \lambda v(G)+o(1)
 \quad\text{uniformly for graphs with } |2\deg_G(x)-N|\le\eta N
 \text{ at every vertex }x.
\]
In the other direction the root conjecture implies this bound for every such \(\eta,\lambda\), since \(v\ge0\). This is a dimension-changing proof of the limiting price criterion. The same-dimension finite replacement bound in *signed_row_contraction.md* additionally works at fixed \(n\).

## A prescribed shrinking degree band

Let \(B(N)\to\infty\), with \(B(N)\le N\). If the limiting maximum density exceeds one half by \(a>0\), then every dimension \(n\) has a square-free graph of density at least \(1/2+a\). This follows by averaging restrictions to coordinate facets, which makes maximum edge density nonincreasing with dimension. For all sufficiently large \(N\), take the largest integer \(n\le B(N)\) of the parity of \(N\), so \(0\le B(N)-n<2\). Its padded graph satisfies simultaneously
\[
 \max_x |D_P(x)|\le B(N),\qquad
 \mathbb E D_P\ge 2a\bigl(B(N)-2\bigr),\qquad
 v(P)\le B(N)^2/N^2.
\]
In particular a uniform bound \(\mathbb E D_G=o(B(N))\) in this joint class for any one prescribed bandwidth would settle the original conjecture. The scale \(B(N)=N^\alpha\), \(1/2<\alpha<1\), lies above the known covered square-free examples of constant centered degree \(\sqrt N\) in dimensions \(N=4^j\). This shrinking-band criterion is sufficient. The fixed-band equivalence above does not supply the rate in its converse.

The finite replay in *degree_band_padding.py* checks every ordered quadruple of square-free two-cube layers, all repeated three-cube layers, and a family with two new pairs. It compares all individual centered degrees and both exact geometric defect counts.
