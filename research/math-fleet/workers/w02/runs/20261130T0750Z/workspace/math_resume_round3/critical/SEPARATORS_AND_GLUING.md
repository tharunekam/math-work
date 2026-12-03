# Connectivity of minimum witnesses and the cost of gluing through two vertices

Let \(h(q)\) be the minimum number of vertices in a finite simple triangle-free graph of chromatic number exactly \(q\). Every graph attaining \(h(q)\), for \(q\ge 2\), is \((q-1)\)-vertex-connected. Moreover, every separator of size exactly \(q-1\) is an independent set. These conclusions apply with arbitrary choices of edges on an order-minimizing witness.

Suppose two triangle-free \(k\)-colorable pieces share exactly two vertices, induce the same graph on them, and have no edges between their unshared vertices. If their union requires more than \(k\ge3\) colors, its order is at least

\[
 2h(k)+1+\left\lceil\frac{h(k-2)}{k-2}\right\rceil .
\]

Mycielski's construction gives the smaller bound \(2h(k)+1\) at every index. The two-vertex conclusion applies to pieces with redundant vertices or edges as well. The arguments below are ordinary mathematical proofs. R2.H2 remains open.

## The boundary coloring lemma

Let \(G\) be triangle-free, let \(S=\{s_1,\ldots,s_t\}\), and let \(C\) be a component of \(G-S\). Suppose every vertex of \(C\) has a neighbor in \(S\). A coloring \(c\) of \(G-C\) from a palette of \(m\ge t+1\) colors always extends to \(G\).

Partition \(C\) by the index of its first neighbor in the displayed order. Part \(I_i\) is independent because it is contained in \(N(s_i)\). It has no edges to earlier terminals, and all its neighbors outside \(C\) belong to \(S\). Give \(I_i\) a color \(b_i\) different from all \(b_1,\ldots,b_{i-1}\) and absent on \(s_i,\ldots,s_t\). There are at most \((i-1)+(t-i+1)=t\) forbidden colors. Distinct part colors handle every edge between parts. Empty parts can also receive labels in this argument.

When \(m=t\), the coloring still extends if two terminals \(x,y\) have different colors under \(c\) and have no common neighbor in \(C\). Order all terminals of color \(c(y)\) other than \(y\) before \(x\), put \(y\) last, and put all remaining terminals between \(x\) and \(y\). Let \(x=s_j\). Before \(j\), the suffix contains the repeated color \(c(y)\), so the number of forbidden colors is at most \(t-1\). Give \(I_j\) color \(c(y)\). Earlier parts avoided this color. No vertex of \(I_j\) sees an earlier terminal, and none sees \(y\) because each sees \(x\). Every later terminal other than \(y\) has color different from \(c(y)\). After stage \(j\), the two forbidden sets overlap in \(c(y)\), the color of both the last terminal and the earlier part \(I_j\). Their union therefore has at most \(t-1\) elements. In particular, an edge in \(G[S]\) provides such a pair in every proper coloring, by triangle-freeness.

## Minimum graphs

An order-minimizing \(G\) of chromatic number \(q\) is vertex-critical. Deleting a vertex leaves at most \(q-1\) colors, since a graph of chromatic number at least \(q\) has an induced subgraph of chromatic number exactly \(q\) by adding vertices one at a time. A minimum graph is connected, since some component otherwise realizes \(q\) on fewer vertices.

Every two distinct vertices of \(G\) are joined by a walk of length three. Adjacent vertices have such a walk by backtracking. For a nonadjacent pair with no such walk, identify the pair, discarding duplicate edges. Their neighborhoods have independent union, since an edge between their neighborhoods would give a walk of length three and each individual neighborhood is independent. The identification produces a triangle-free graph on one fewer vertex. Its chromatic number is at least \(q\) by pullback of colorings, which contradicts minimality by the preceding truncation observation.

Now suppose \(S\) is a separator. Vertices in two different components of \(G-S\) cannot both lack neighbors in \(S\). Indeed a walk of length three between them must visit \(S\) at one of its two internal vertices, adjacent to the corresponding endpoint. Thus all but at most one component are dominated by \(S\). Pick a dominated component \(C\). Since \(C\) is nonempty, vertex-criticality gives a \((q-1)\)-coloring of \(G-C\). If \(|S|\le q-2\), the boundary lemma extends it, a contradiction. If \(|S|=q-1\) and \(S\) contains an edge, the second part of the same lemma extends it, again a contradiction. A \(q\)-chromatic graph has at least \(q\) vertices, which supplies the order condition in the definition of \((q-1)\)-connectivity. For \(q=2\) the minimum graph is \(K_2\), which is connected. The five-cycle shows that equality in the connectivity bound can occur at \(q=3\).

## A numerical bound for a nonminimum critical graph

Suppose \(G\) is finite, triangle-free and vertex-critical of chromatic number \(q\), and \(S\) is a separator of order \(1\le t\le q-2\). Let \(C_1,\ldots,C_p\) be the components of \(G-S\). Set \(R_i=C_i\setminus N(S)\), where \(N(S)\) is the union of the open neighborhoods of the terminals. Then

\[
 \chi(G[R_i])\ge q-t,\qquad
 |G|-h(q)\ \ge\ \sum_{i=1}^p\alpha(G[R_i])-\max_i\alpha(G[R_i])
 \ \ge\ (p-1)\left\lceil\frac{h(q-t)}{q-t}\right\rceil .
\]

Fix \(C=C_i\) and obtain a \((q-1)\)-coloring of \(G-C\). If \(R_i\) is empty, the first boundary lemma extends it. Otherwise suppose \(1\le r=\chi(G[R_i])\le q-1-t\). Reserve \(r\) colors for \(R_i\), including \(c(s_t)\), and color \(R_i\) from those colors. Its vertices have no neighbors in \(S\) or the other components. Partition \(C\setminus R_i\) as in the boundary lemma and use only the remaining palette, which has at least \(t\) colors. For part \(j\), at most \(t-j\) remaining colors occur on the suffix because the color of \(s_t\) was reserved. Together with the \(j-1\) earlier part colors at most \(t-1\) are forbidden. This extends the whole coloring, a contradiction.

Choose a maximum independent set \(J_i\subseteq R_i\) in each component. Identify each \(J_i\) injectively with vertices of a single independent set of order \(\max_i|J_i|\), leaving all other vertices untouched and keeping the union of all edges. The resulting graph is simple and triangle-free. A triangle cannot use two identified vertices, which are independent. If it uses one identified vertex and two unmerged neighbors, neither neighbor is in \(S\), so an edge between them would place them in a single component. Injectivity on that component would then give a triangle in \(G\). The identification is a graph homomorphism, so the new graph needs at least \(q\) colors and has order at least \(h(q)\). This gives the middle bound. A triangle-free graph of chromatic number at least \(s\ge1\) contains an induced subgraph of chromatic number exactly \(s\) and order at least \(h(s)\). Its largest color class has at least \(\lceil h(s)/s\rceil\) vertices. Taking \(s=q-t\) gives the final bound.

In particular, for \(t=o(q)\) the known \(h(s)=\Theta(s^2\log s)\) implies an order excess of at least \(\Omega((p-1)q\log q)\). This estimate allows excess sublinear in \(h(q)\) when \(p\) is fixed.

## Two overlapping terminals

Let \(A,B\) be the two pieces, with \(A\cap B=\{x,y\}\). At least one proper coloring from a \(k\)-color palette exists on each piece. A coloring of one piece can be aligned with a coloring of the other by permuting colors if and only if both give the same equality relation on \(x,y\). If their union is not \(k\)-colorable, the two nonempty sets of realizable relations are disjoint. The terminals cannot form an edge, which would leave only one relation. After possibly exchanging the pieces, \(A\) always colors them alike and \(B\) always colors them differently.

The graph \(A-x\) requires \(k\) colors. A coloring with at most \(k-1\) colors could give \(x\) a fresh color distinct from that of \(y\), contradicting the equality property of \(A\). Thus \(|A|\ge h(k)+1\). Write \(C=B-\{x,y\}\) and \(T=(N_B(x)\cup N_B(y))\cap C\). Every \(k\)-palette coloring of \(C\) uses all \(k\) colors on \(T\), since a missing color could be given to both nonadjacent terminals in \(B\). In particular \(\chi(C)=k\). For every independent \(I\subseteq C\setminus T\), one has \(\chi(C-I)=k\). Otherwise a coloring with \(k-1\) colors could be extended with a fresh color on \(I\), missing that color on \(T\).

The set \(T\) is covered by the two independent terminal neighborhoods, so \(\chi(C\setminus T)\ge k-2\). For \(k\ge3\) the largest color class in an induced subgraph with exactly \(k-2\) colors supplies an independent \(I\) of size at least \(\lceil h(k-2)/(k-2)\rceil\). Since \(|C-I|\ge h(k)\) and the union has order \(|A|+|C|\), the claimed lower bound follows. At the first endpoint \(k=3\), \(h(1)=1\), so an increase to four colors requires at least \(2h(3)+2=12\) vertices if the pieces overlap at only two vertices. The standard 11-vertex Mycielski construction bypasses this type of gluing.

The connectivity theorem, the boundary repair, and the two-terminal estimate here are established directly. No claim of priority or kernel verification is made.
