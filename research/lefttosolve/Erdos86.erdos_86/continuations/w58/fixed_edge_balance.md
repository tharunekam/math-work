# Exact signed square imbalance at a specified edge count

Let \(G\) be a square-free subgraph of \(Q_n\), \(n\ge2\). Write \(W=2^{n-1}\) and \(m=e(G)=dW+k\), where \(0\le k<W\). The signed statistic \(s\) is the fraction of empty coordinate squares minus the fraction containing precisely two opposite edges. Then
\[
s\ \ge\
\frac{(W-k)(2d-n)^2+k(2d+2-n)^2-nW}{Wn(n-1)}.
\]
Equality holds exactly when all degrees belong to \(\{d,d+1\}\). Indeed the signed square identity in *signed_square_prices.md* expresses \(s\) in terms of the vertex average of \((2D-n)^2\). Among integers with fixed sum, a pair of degrees differing by at least two strictly lowers its squared sum when a unit moves from the larger to the smaller. The minimum therefore has \(2k\) vertices of degree \(d+1\) and \(2W-2k\) of degree \(d\). Any square-free graph realizing these degrees attains the universal lower bound, hence proves exact minimization at its edge count.

The deficit above this lower bound has an exact formula. If \(s_{\mathrm{sec}}\) denotes the displayed lower expression and \(D\) is the degree of a uniformly random vertex, then
\[
s-s_{\mathrm{sec}}=\frac{4}{n(n-1)}\,\mathbb E[(D-d)(D-d-1)] .
\]
Each degree outside \(\{d,d+1\}\) contributes at least two to the expectation's integrand. Therefore the fraction of such vertices is at most \(n(n-1)(s-s_{\mathrm{sec}})/8\), including at edge counts for which attainability is unknown.

## A construction preserving the integer equality condition

A spanning \(d\)-regular bipartite graph can be partitioned into \(d\) perfect matchings. When \(d>0\), the \(d|S|\) incident edges from a subset \(S\) of either part end at vertices of total capacity \(d|N(S)|\). Hall's theorem produces a perfect matching. Repeating after its removal proves the partition. Take whole matchings and any prefix of the next matching. Every resulting edge count has degrees in two adjacent levels. If a square-free \(d\)-regular spanning graph comes with an additional disjoint matching of \(h\) edges whose union is square-free, the same construction covers every integer \(0\le m\le dW+h\). More generally, deleting \(h\) disjoint edges whose endpoints all have the higher of two adjacent degrees gives all sizes from \(m-h\) through \(m\).

For the lift from \(Q_r\) to \(Q_{r+2}\), place four copies of a square-free graph \(H\) in the old-coordinate layers. Above each old vertex \(x\), retain the perfect matching in the new two-cube along the first new axis for even \(|x|\), and the second for odd \(|x|\). Old-coordinate squares are square-free inside their layers. Each square in the two new axes contains just two opposite edges. In a mixed square, an old flip reverses parity, so at most one edge in its new direction is present.

Every lifted degree increases by one. If \(H\) has degrees \(a,a+1\), every vertex of lifted degree \(a+2\) lies above an old high vertex. The new matching edges above precisely those old high vertices cover every lifted high vertex once. Removing all these edges yields an \((a+1)\)-regular spanning subgraph. Thus the lift admits the perfect-matching interpolation for every edge count through its endpoint, even when the high vertices of \(H\) induce an edgeless graph. The mean degree at the endpoint increases by one with each lift.

Starting with a single edge in \(Q_1\) and a cubic spanning square-free graph in \(Q_4\) gives every edge count through mean degree \(\lfloor n/2\rfloor+1\) for \(n\ge3\). For the four-cube seed remove the matching
\[
(0,1),(2,6),(3,11),(4,12),(5,7),(8,10),(9,13),(14,15).
\]
Vertex labels are binary integers. Every vertex occurs once, and each of the 24 coordinate squares contains exactly one removed edge. The replay checks the latter assertion by scanning the faces of the resulting cubic graph.

## Finite witnesses and larger dimensions

The following integer intervals consist entirely of attained equality cases. Each hexadecimal graph mask used by the replay is embedded in *fixed_edge_balance.py*. Edge bits are axis-major and then ordered by increasing lower numerical endpoint.

| Dimension | Edge counts verified | Source of the upper endpoint |
| --- | --- | --- |
| 2 | 0–3 | A three-edge path |
| 3 | 0–9 | A regular eight-cycle and a nine-edge seed |
| 4 | 0–24 | The cubic spanning graph above |
| 5 | 0–56 | The degree-3/4 seed has a matching covering all 16 high vertices |
| 6 | 0–132 | The cubic four-cube lift, three explicit masks for sizes 129–131 and a degree-4/5 maximum with eight independent high vertices |
| 7 | 0–304 | The degree-4/5 seed has a matching covering all 96 high vertices |
| 8 | 0–682 | The six-cube lift and a 29-edge matching in the degree-5/6 seed |

For \(Q_8\) the lift of the 132-edge \(Q_6\) seed has \(4\cdot132+128=656\) edges. There are 32 high vertices, all covered by the 16 new matching edges above the eight old high vertices. The lift covers sizes 0–656. The 682-edge seed has 84 high vertices. Their induced graph has 48 edges and a maximum matching of size 29. Deleting successive edges of this matching gives sizes 653–682. These ranges overlap. The replay certifies every claimed maximum matching size with a vertex cover of the same cardinality. The claim at 682 concerns its fixed-size signed minimum regardless of the unrestricted extremal edge count of \(Q_8\).

The five-cube seed is a representative from *q5_dense_reps.txt*, the six-cube seed from *q6_132_classes.txt*, and the seven-cube seed is the first row of *q7_extended_classes.txt*. The eight-cube mask is the member of the 100 examined 682-edge graphs attaining \(s=-1/896\). Its inclusion here makes verification independent of reproducing an isomorphism catalogue. The finite witnesses imply equality at every edge count of mean degree at most \((n-7)/2+19/4\) for odd \(n\ge7\), and at most \((n-8)/2+341/64\) for even \(n\ge8\), by the two-axis lift. These ranges establish a finite improvement above one-half density that tends to zero as the dimension tends to infinity.

Run `python3 -B fixed_edge_balance.py`. For every claimed size the script constructs an actual graph, enumerates all coordinate squares, counts the two signed square types and computes the full vertex-degree list. Its stdout is reproduced in *fixed_edge_balance.txt*.
