# Empty squares, signed adjacency and the variation of retained degree

Let \(H\subseteq Q_n\), \(n\ge3\), be a square-free graph. Write \(D(x)\) for its retained degree, \(p\) for its retained edge fraction, and \(z\) for the fraction of geometric squares with exactly two retained edges in either configuration. Put
\[
 s(x)=2D(x)/n-1,\qquad
 V=\mathbb E_{x,i}|s(x)-s(x+e_i)|,\qquad g(x)=s(x)_+,
\]
where the vertex and axis are independently uniform. Then the exact finite moment bound is
\[
 \mathbb E g^3\le \frac{\mathbb E g}{n}
       +\frac{n-1}{n}V+\frac{(n-1)(n-2)}{n^2}z.                 \tag{1}
\]
Consequently
\[
 p\le\frac12+\frac1{2\sqrt n}+\frac12(V+z)^{1/3}.             \tag{2}
\]
Every sequence with \(V\to0\) and \(z\to0\) therefore has \(\limsup p\le1/2\). A sequence of density at least \(1/2+\epsilon\) must have \(\liminf(V+z)\ge8\epsilon^3\).

## Four vertices of an empty square

Fix an empty square \(F\) and a transverse direction \(k\). Its four \(k\)-edges are the rungs of a three-cube. If that three-cube has no two-edge square, a side face with both of its rungs retained must retain its opposite edge, since its base edge is absent. If just one rung is retained, it must omit the opposite edge. Four retained rungs would therefore force a full translated square. Three would force exactly two adjacent edges in the translated square. Thus at most two rungs are retained. When two adjacent rungs are retained, the unique mandatory top edge is the only top edge, since the optional opposite edge would give a two-edge square. In particular the four detour-direction sets of an empty square are pairwise disjoint in the exact \(z=0\) class.

If the whole graph has \(z=0\), summing the rung counts over all \(n-2\) transverse axes gives
\[
 \sum_{x\in F}D(x)\le2(n-2),\qquad\sum_{x\in F}s(x)\le-8/n.    \tag{3}
\]

## The exact three-dimensional error budget

In any square-free three-cube, let \(r_F\) be the number of rungs above an empty face \(F\), and let \(N_2\) count its two-edge faces. Then
\[
                 \sum_{F\ {\rm empty}}(r_F-2)_+\le2N_2.     \tag{4}
\]
An empty face with at least three retained rungs has no adjacent empty face. Such a neighbor would contain two of its rungs. Hence faces making a positive contribution to the left side number at most two, and two of them must be opposite.

If just one face contributes, its contribution is at most two. It forces some two-edge face by the preceding rung argument, so (4) follows. If two opposite empty faces contribute, they share the same rungs. Three retained rungs give two two-edge side faces, and four give four. Their total contributions are respectively two and four, proving (4) in these cases. The factor two is attained, for example, by the axis-major three-cube mask \(\mathtt{15f}\), whose face histogram is \((1,0,1,4,0)\).

For an empty square in \(Q_n\), write \(r_{F,k}\) for the rung count on direction \(k\). Its mean signed degree satisfies the exact identity
\[
 \bar s_F=-\frac2n+\frac1{2n}\sum_{k\notin F}(r_{F,k}-2).
\]
Thus
\[
 \mathbf1_{\{F\ {\rm empty}\}}(\bar s_F)_+
 \le\frac1{2n}\mathbf1_{\{F\ {\rm empty}\}}
                      \sum_{k\notin F}(r_{F,k}-2)_+.
\]
Sampling a square and a transverse axis gives a uniform three-face with a uniform one of its six faces. Averaging (4) therefore yields
\[
 \mathbb E_F\!\left[\mathbf1_{\{F\ {\rm empty}\}}(\bar s_F)_+\right]
                  \le\frac{n-2}{n}z.                       \tag{5}
\]

## The positive-degree moment

Write \(\sigma_i(x)=+1\) on a retained edge and \(-1\) on a missing edge, and let \(q_F(x)=\sigma_i(x)\sigma_j(x)\) at the corners of an \(ij\)-square. This product is uniformly \(+1\) on an empty square and uniformly \(-1\) on a square with an opposite retained pair. On a one-edge, three-edge, or adjacent-two-edge square, two corners have each sign.

For \(g=s_+\), the average \(\overline{gq}_F\) equals \(\bar g_F\) on an empty square, is nonpositive on an opposite-pair square, and is at most \(\operatorname{osc}_F(s)/2\) in the balanced cases. Here oscillation is the difference of the largest and smallest corner values. On an empty square the identity \(u_+=(u+|u|)/2\) and the triangle inequality give
\[
 \bar g_F\le(\bar s_F)_+
       +\frac12\,\overline{|s-\bar s_F|}
 \le(\bar s_F)_++\frac12\operatorname{osc}_F(s).
\]
The oscillation is at most half the total absolute change on the four perimeter edges. Both perimeter paths from a minimizing corner to a maximizing corner account for that change. Consequently \(\mathbb E_F\operatorname{osc}_F(s)\le2V\). Together with (5), this proves
\[
              \mathbb E_F\overline{gq}_F\le V+\frac{n-2}{n}z.
\]
A uniform corner and pair of distinct directions can equivalently be sampled by first choosing the vertex. The conditional mean of the sign product there is \((ns(x)^2-1)/(n-1)\). Since \(g s^2=g^3\), rearranging gives (1).

To obtain (2), put \(m=\mathbb Eg\). Jensen gives \(m^3\le m/n+V+z\). If \(m\le1/\sqrt n\), the bound follows immediately. Otherwise write \(m=1/\sqrt n+t\), where \(t>0\). Expansion gives
\[
              m^3-m/n=t^3+3t^2/\sqrt n+2t/n\ge t^3.
\]
Use \(2p-1=\mathbb Es\le m\).

For exact integer replay, let \(t(x)=2D(x)-n\), and let \(E_2\) be the number of geometric two-edge squares. Formula (1) is precisely
\[
 \sum_x t(x)_+^3\le n\sum_x t(x)_+
       +(n-1)\sum_{x,i}|t(x)-t(x+e_i)|+8(n-2)E_2.           \tag{6}
\]
The ordered sum over \((x,i)\) counts each undirected cube edge twice.

## Empty-square incidence and degree variance

Let \(b(x)\) count the empty squares through \(x\), let \(a_0\) be the empty-square fraction, and put \(r(x)=b(x)/\binom n2\). Thus \(\mathbb Er=a_0\) and \(0\le r\le1\). Summing the untruncated mean-corner identity and using (4) gives the exact integer inequality
\[
              \sum_x b(x)t(x)\le-8E_0+4(n-2)E_2,           \tag{7}
\]
where \(E_0\) is the number of empty squares. This is equivalent to
\[
          \mathbb E(rs)\le-\frac2n a_0+\frac{n-2}{n}z.
\]
Write \(\mu=\mathbb Es=2p-1\) and \(\nu=\operatorname{Var}(s)\). Cauchy–Schwarz and \(\operatorname{Var}(r)\le a_0(1-a_0)\) imply
\[
 \left[(\mu+2/n)a_0-\frac{n-2}{n}z\right]_+^2
                         \le \nu a_0(1-a_0).              \tag{8}
\]
The finite replay checks both (7) and (8) by clearing all denominators.

If \(o\) is the opposite-only-square fraction, the signed second-moment identity is
\[
       \mathbb E s^2=\frac1n+\frac{n-1}{n}(a_0-o).
\]
Consequently any sequence with \(p\to(1+\mu)/2>1/2\) and \(z\to0\) satisfies
\[
                    \liminf\operatorname{Var}(s)\ge\mu^4.
\]
For a convergent subsequence of the variance, the second-moment identity and \(0\le o\le z\) give \(a_0\to\mu^2+\nu\). Passing to (8) yields \(\mu^2 a_0^2\le\nu a_0(1-a_0)\), so \(\nu\ge\mu^2a_0\ge\mu^4\). Every subsequential limit has this property. Retaining the factor \(1-a_0\) gives the sharper necessary inequality
\[
 \nu^2+(2\mu^2-1)\nu+\mu^4\le0.
\]
Its discriminant is \(1-4\mu^2\), so necessarily \(0<\mu\le1/2\) and
\[
 \liminf\operatorname{Var}(s)\ge
 \frac{1-2\mu^2-\sqrt{1-4\mu^2}}2.
\]
Thus vanishing two-edge-face frequency also forces a quantitative degree-variance obstruction to a positive density excess.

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

The executable *empty_square_degree_variation.js* checks the robust inequality on every square-free cube of dimensions two and three. In the exact no-two cases it separately multiplies the signed matrix, compares every entry of its square and verifies the cubic-moment identity. It repeats those checks on the six-dimensional witness and directly tests its four detours. It also verifies the three-dimensional budget on all 2,902 square-free three-cubes and all 160 three-faces of that witness, and checks the exact integer moment (6). Run `node empty_square_degree_variation.js` and compare to *empty_square_degree_variation.json*.


## Star replacement in the exact class

Suppose \(z=0\), and suppose that replacing all edges incident to any single vertex by another square-free star cannot increase the number of retained edges. The complementary star at a vertex is always feasible. A newly full square would have had both root edges missing and its two opposite edges retained, giving a forbidden two-edge square in the original graph. The complementary star has \(n-D(x)\) edges, so local optimality gives \(D(x)\ge n/2\) at every vertex.

An empty square would then have corner-degree sum at least \(2n\), whereas the four-rung bound gives at most \(2(n-2)\). Consequently there are no empty squares. Every square has one or three retained edges. The graph is therefore the positive edge set of a switching of the fully frustrated signing, and the covered-square Clifford bound applies. This proves the implication in every dimension at least two, with the two-dimensional case obtained by the same corner count. It also shows directly that a no-two graph with minimum degree at least \(n/2\) has no empty square.

The local optimality hypothesis holds for every global edge maximum. The replay checks the feasible complementary star separately at every vertex of every no-two graph through dimension three and of the displayed six-dimensional witness.

The Lean module `StarComplement.lean` constructs the competitor on the actual cube and proves the subtraction-free identity
\[
 |E(H^{\mathrm{star}(x)})|+2D_H(x)=|E(H)|+n.
\]
Its final theorem `MathFleet.W58.StarComplement.no_empty_of_maximal` uses the canonical embedded-four-cycle exclusion and compares H with every square-free cube subgraph. The earlier `NoTwoDegree.lean` supplies the corner-degree argument. These complete written sources have independent static review and await pinned kernel checking. The executable also checks the exact edge identity at every complementary-star test.
