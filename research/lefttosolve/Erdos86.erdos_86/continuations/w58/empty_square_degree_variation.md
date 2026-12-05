# Empty squares, signed adjacency and the variation of retained degree

Let \(H\subseteq Q_n\), \(n\ge3\), be any square-free graph. Write \(D(x)\) for its retained degree, \(p\) for its retained edge fraction, \(v\) for its empty-square fraction, and \(z\) for its fraction of squares with exactly two retained edges in either configuration. Put
\[
 s(x)=2D(x)/n-1,\qquad
 V=\mathbb E_{x,i}|s(x)-s(x+e_i)|,
\]
where the vertex and axis are independently uniform. Then
\[
 \mathbb E s(x)_+^3\ \le\ \frac1n+3V+6z.
\]
In particular, every sequence with \(V\to0\) and \(z\to0\) has \(\limsup p\le1/2\). For a sequence with density at least \(1/2+\epsilon\), the same inequality gives \(3V+6z\ge 8\epsilon^3-1/n\). No extremality or saturation assumption is used.

## Four vertices of an empty square

Fix an empty square \(F\) and a transverse direction \(k\). Its four \(k\)-edges are the rungs of a three-cube. If that three-cube has no two-edge square, a side face with both of its rungs retained must retain its opposite edge, since its base edge is absent. If just one rung is retained, it must omit the opposite edge. Four retained rungs would therefore force a full translated square. Three would force exactly two adjacent edges in the translated square. Thus at most two rungs are retained. When two adjacent rungs are retained, the unique mandatory top edge is the only top edge: the opposite optional edge would give a two-edge square. In particular the four detour-direction sets of an empty square are pairwise disjoint in the exact \(z=0\) class.

If the whole graph has \(z=0\), summing the rung counts over all \(n-2\) transverse axes gives
\[
 \sum_{x\in F}D(x)\le2(n-2),\qquad\sum_{x\in F}s(x)\le-8/n .
\]
For general \(H\), let \(\beta_F\) be the fraction of the transverse three-cubes of \(F\) containing any two-edge square. Every bad three-cube has at most four retained rungs, so the average \(\bar s_F\) over the four corners satisfies \(\bar s_F\le -2/n+((n-2)/n)\beta_F\) for empty \(F\). Sampling a square and a transverse direction gives a uniform three-face, and the union bound on its six squares yields \(\mathbb E_F\beta_F\le6z\). Here \(\beta_F\) can be defined on all squares, including nonempty ones.

## A positive-degree moment

Write \(\sigma_i(x)=+1\) on a retained edge and \(-1\) on a missing edge, and let \(q_F(x)=\sigma_i(x)\sigma_j(x)\) at the four corners of an \(ij\)-square. This product is uniformly \(+1\) on an empty square and uniformly \(-1\) on a square with an opposite retained pair. On each one-edge, three-edge, or adjacent-two-edge square, two corners have each sign.

For \(g(x)=s(x)_+\), it follows that \(\overline{gq}_F=\bar g_F\) on an empty square, is nonpositive on an opposite-pair square, and is at most \(\operatorname{osc}_F(s)/2\) otherwise. The oscillation is the difference of the maximum and minimum corner values. It is at most half the total absolute change on the four perimeter edges since both paths around the perimeter from a minimizer to a maximizer account for that change. Therefore \(\mathbb E_F\operatorname{osc}_F(s)\le2V\). On an empty square,
\[
 \bar g_F\le(\bar s_F)_++\operatorname{osc}_F(s)\le\beta_F+\operatorname{osc}_F(s).
\]
Thus \(\mathbb E_F\overline{gq}_F\le6z+3V\). A uniform corner and pair of distinct directions can equivalently be sampled by first choosing the vertex. The conditional mean of the sign product there is \((n s(x)^2-1)/(n-1)\). Rearranging the preceding inequality gives the displayed bound on \(\mathbb E s_+^3\). Finally \((2p-1)_+^3\le\mathbb E s_+^3\) by convexity.

## Exact signed matrix identity when no square has two edges

Let \(A\) be the symmetric matrix with entry \(+1\) on retained cube edges, \(-1\) on missing cube edges and zero elsewhere. Let \(B\) be the ordinary adjacency matrix joining the two diagonals of every empty square (two distinct diagonal pairs per square). On a nonempty square with one or three retained edges, the two length-two signed path contributions between opposite corners cancel. On an empty square they are both \(+1\). No other off-diagonal pairs can contribute. Consequently
\[
 A^2=nI+2B.
\]
With \(\mathbf1\) the all-ones vector and \(b=B\mathbf1\), \(b(x)\) equals the number of empty squares through \(x\), while \((A\mathbf1)(x)=2D(x)-n\). The four-corner bound gives
\[
 \langle B\mathbf1,A\mathbf1\rangle\le-8\,\#\{\text{empty squares}\}
      =-2\langle\mathbf1,B\mathbf1\rangle .
\]
Since \(A\) is symmetric,
\[
 \langle\mathbf1,A^3\mathbf1\rangle\le
 n\langle\mathbf1,A\mathbf1\rangle-4\langle\mathbf1,B\mathbf1\rangle .
\]
These are finite statements about the given retained graph. They single out degree variation and two-edge-square density in the unrestricted problem; proving that a maximizing sequence can avoid both remains a separate obligation.

## A fixed twelve-cycle persists without two-edge squares

The no-two condition alone does not eliminate the four designated detours from the earlier six-dimensional obstruction. On \(Q_6\), use the axis-major mask
\[
 \mathtt{c303500080a0c0000023a001200130001002000500204}.
\]
Within each direction, index bit-zero endpoints by their integer labels with the direction bit deleted. This graph has 29 edges. Its complete histogram of two-faces by retained edge count \(0,1,2,3,4\) is \((137,82,0,21,0)\). The cyclic base square has vertices \(0,1,3,2\), and directions \(2,3,4,5\) furnish the respective three-edge detours around its four sides. In particular the resulting twelve-cycle is retained and has negative standard cube sign. This is a finite sparse example, with no near-maximizing assertion.

The executable *empty_square_degree_variation.js* checks the robust inequality on every square-free cube of dimensions two and three. In the exact no-two cases it separately multiplies the signed matrix, compares every entry of its square and verifies the cubic-moment identity. It repeats those checks on the six-dimensional witness and directly tests its four detours. Run `node empty_square_degree_variation.js` and compare to *empty_square_degree_variation.json*.


## Star replacement in the exact class

Suppose \(z=0\), and suppose that replacing all edges incident to any single vertex by another square-free star cannot increase the number of retained edges. The complementary star at a vertex is always feasible. A newly full square would have had both root edges missing and its two opposite edges retained, giving a forbidden two-edge square in the original graph. The complementary star has \(n-D(x)\) edges, so local optimality gives \(D(x)\ge n/2\) at every vertex.

An empty square would then have corner-degree sum at least \(2n\), whereas the four-rung bound gives at most \(2(n-2)\). Consequently there are no empty squares. Every square has one or three retained edges. The graph is therefore the positive edge set of a switching of the fully frustrated signing, and the covered-square Clifford bound applies. This proves the implication in every dimension at least two, with the two-dimensional case obtained by the same corner count. It also shows directly that a no-two graph with minimum degree at least \(n/2\) has no empty square.

The local optimality hypothesis holds for every global edge maximum. The replay checks the feasible complementary star separately at every vertex of every no-two graph through dimension three and of the displayed six-dimensional witness.
