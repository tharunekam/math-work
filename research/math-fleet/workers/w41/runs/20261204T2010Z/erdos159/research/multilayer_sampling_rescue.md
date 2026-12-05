# Retained labels that can still be added to terminal local minima

Let \(X_0\supseteq\cdots\supseteq X_k\) be a chain of genuine pentagon-opposite sets, or subsets of them, in a finite \(C_4\)-free graph \(G\). Triangles are allowed. Let \(B\) be the union of its \(2k\) exclusive sides, and let \(U\subseteq X_k\) be arbitrary. Each terminal \(x\) has exactly \(2k\) neighbors in \(B\), comprising its support \(\Lambda_x\) of one label on every side. Put \(a=\alpha(G[X_0])\).

## Conditioning first on the terminal vertex

Independently retain each label \(b\in B\) with its own probability \(t_b\in[0,1]\). Write \(T(A)=\prod_{b\in A}t_b\). Let \(Z\) be the induced graph on the terminals having every label retained. Give each vertex of \(Z\) an independent uniform priority and take the local minima \(K\), relative to their \(Z\)-neighbors. Then
\[
\Pr(x\in K)=T(\Lambda_x)\int_0^1
\prod_{y\in N_U(x)}\left(1-sT(\Lambda_y\setminus\Lambda_x)\right)\,ds. \tag{1}
\]
Indeed, two distinct neighbors of \(x\) cannot have any label in common: such a label and \(x\) would be distinct common neighbors. After conditioning on all labels of \(x\) being retained, the remaining sets of labels that control its neighbors are therefore pairwise disjoint. Conditioning also on the priority \(s\) of \(x\) gives (1). If \(T(\Lambda_x)=0\) the identity follows directly.

## Conditioning first on the survivor graph

For \(b\in B\), let \(\mathcal C_b(Z)\) be the components of \(G[N_Z(b)]\). They are isolated vertices and disjoint edges. Write \(d_Z(x)\) for degree in \(Z\). There is an exact conditional probability of being able to include \(b\) after the minima have been chosen:
\[
Q_b(Z)=\Pr(N(b)\cap K=\varnothing\mid Z)
=\prod_{C\in\mathcal C_b(Z)}
 \left(1-\sum_{x\in C}\frac1{1+d_Z(x)}\right). \tag{2}
\]
For different components \(C,C'\), the unions of the closed \(Z\)-neighborhoods of their members are disjoint. In fact different-component vertices are nonadjacent. A common neighbor in \(Z\) would be a second common neighbor besides \(b\), making a four-cycle. Thus the minimum events in distinct components use independent priority coordinates. For an isolated member \(x\) of \(N_Z(b)\), its probability of being a minimum is \(1/(1+d_Z(x))\). For a two-vertex component, its two minimum events are mutually exclusive because the endpoints are adjacent. This proves (2), including the empty product.

For a weight function \(q\) on \(B\), let \(\alpha_q(B)=\max_{A\text{ independent in }G[B]}\sum_{b\in A}q_b\). Conditional on \(Z\), choose an independent \(A\) attaining \(\alpha_{Q(Z)}(B)\). After deciding \(K\), add every vertex in \(A\setminus N(K)\). Linearity of expectation gives
\[
a\ \ge\ \mathbb E_Z\!\left[\sum_{x\in Z}\frac1{1+d_Z(x)}
                         +\alpha_{Q(Z)}(B)\right]. \tag{3}
\]
The first term also equals the sum of (1) after expectation. Formula (2) includes retained labels incident to surviving terminals whose neighbors all failed the local priority test. For any realized label sample, every unretained label has \(Q_b(Z)=1\). Therefore the weighted side term is at least the maximum independence number of the unretained side graph for that sample. The inequality can be strict even with every label retained and with surviving neighbors of \(b\).

## A constraint on labels with few terminal neighbors

Assume triangle-freeness, use all labels (\(t_b=1\)), and suppose \(U\) has minimum degree \(r\ge1\). Write \(m_b=|N_U(b)|\). There are no two-vertex components in \(\mathcal C_b(U)\), and
\[
Q_b(U)=\prod_{x\in N_U(b)}\frac{d_U(x)}{1+d_U(x)}
\ \ge\ (r/(r+1))^{m_b}. \tag{4}
\]
Equality holds throughout (4) for \(r\)-regular \(U\). For a single layer \(i\), its two sides \(A=L_i\cup R_i\) are jointly independent. For \(\lambda\ge0\), (3) and \((1+1/r)^r\le e\) give
\[
|\{b\in A:m_b\le\lambda r\}|
\ \le\ e^\lambda\left(a-\sum_{x\in U}\frac1{1+d_U(x)}\right). \tag{5}
\]
At layer \(i\) (numbered from zero), one may subtract another \(4i\) on the right inside the parentheses: the \(4i\) earlier labels of that pivot's endpoints are always free and jointly independent with both its sides, as in the simultaneous lifting note. For \(r\)-regular \(U\), (3) also yields, with \(s=|L_i|+|R_i|>0\),
\[
a\ \ge\ 4i+\frac{|U|}{r+1}+s\,(r/(r+1))^{2|U|/s},
\]
by convexity since the terminal vertices use \(2|U|\) labels on this pair of sides, counting repetitions. Thus nearly saturating the terminal local-minimum bound forces almost every label on a wide side to have many terminal neighbors.

## A restriction on the possible independence gain at fixed depth

For any chosen terminal set \(K\), even optimal use of every side label adds at most \(\alpha(G[B])\le|B|\). The following family has genuine growing chains and \(|B|=o(\alpha(G[X_k]))\).

Fix any nonempty triangle- and four-cycle-free seed \(H\) on \(h\) vertices and a prime \(t>2k\). The terminal graph is \(t^2\) disjoint copies of \(H\), with vertices \((i,j,x)\), where \((i,j)\in\mathbb F_t^2\) and \(x\in V(H)\). Starting from this terminal graph, add \(k\) layers from the inside out. Each new layer consists of adjacent poles, new left and right arms, and edges from the left (respectively right) pole to all the arms of its own side. Use a different slope \(\lambda\in\mathbb F_t\) on each of the \(2k\) sides. On that new side, join each terminal vertex \((i,j,x)\) to its label \((x,i+\lambda j)\). This creates \(th\) such arms. Give every already-present nonterminal vertex its own fresh private label on the new side and join it there.

Each new pivot's opposite set is exactly the graph that was present before that layer. The construction preserves girth at least five. Two old terminals sharing a new label have the same type \(x\) and lie in different seed blocks, so they are nonadjacent and have no common terminal neighbor. They cannot have an old label in common because two different slopes determine \((i,j)\) uniquely. They have no other old nonterminal neighbor. Private labels have just one old neighbor. Thus a new triangle or four-cycle cannot use just one new arm. No two old vertices have both new labels in common. A four-cycle through a new pole but not the pole edge would need an old vertex meeting two arms on that side, and a cycle using the pole edge has length at least five.

If \(S_j\) is the number of nonterminals after \(j\) layers, then \(S_0=0\) and \(S_{j+1}=3S_j+2th+2\). Consequently
\[
S_k=(th+1)(3^k-1),\qquad
t^2\alpha(H)\le a\le t^2\alpha(H)+S_k .
\]
For fixed \(H,k\) the relative contribution of all sides tends to zero as \(t\) grows. The same holds at growing \(k\) whenever \(3^k h/(t\alpha(H))\to0\). For example, take \(k\) proportional to \(\log t\) with coefficient below \(1/\log3\). No use of nonuniform probabilities, retained-label rescue, or exact independent-set optimization restricted to those sides can force a uniform relative drop along these chains. For \(k\ge2\) the outer private arms have degree two. The example supplies neither the large-minimum-degree hypothesis of a least counterexample nor an order near the quadratic Ramsey scale. An unrestricted fixed power saving would require another connection to those hypotheses.

## Exact replay

Run `python3 -B multilayer_sampling_rescue_check.py`. The script uses exact rational rates, exhaustive label-retention outcomes and explicit priority permutations. It verifies (1) and (2) on terminal sets containing edges, including cases where a label forms a triangle with two terminals. It also checks a two-layer chain. It checks all induced triangle and four-cycle conditions and the full opposite sets at every constructed layer in the affine examples. Counts are in `multilayer_sampling_rescue_results.json`.
