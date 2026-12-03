# An upper bound from colourings that extend across a common induced subgraph

Let \(B\) be a finite triangle-free \(k\)-chromatic graph, let \(A\) be an induced subgraph, and set \(s=|V(B)|-|V(A)|>0\). Let \(\Gamma\) be any subgroup of \(\operatorname{Aut}(A)\). A colouring pattern of \(A\) is a partition of its vertices into at most \(k\) nonempty independent sets, with the empty partition allowed for empty \(A\). This records proper colourings up to permutation of a palette of \(k\) names. Write \(X\) for these patterns and \(E\subseteq X\) for those obtained by restriction of proper \(k\)-colourings of \(B\). For each orbit \(O\) of \(\Gamma\) on \(X\), write \(\rho_O=|E\cap O|/|O|\).

For any integer \(t\ge1\), the finite numerical criterion

\[
 \sum_O |O|\rho_O^t<1
 \quad\Longrightarrow\quad h(k+1)\le |V(B)|+(t-1)s                         \tag{1}
\]

constructs a witness by taking \(t\) copies of \(B\) that share a single copy of \(A\). To attach copy \(i\), identify its induced \(A\) with the common copy through an automorphism \(\gamma_i\in\Gamma\). Keep the remaining vertices of different copies disjoint and add no edges between them. Every triangle of the union would lie in one copy, so the union is triangle-free. Its order is \(|V(A)|+ts\).

A proper colouring of the union with at most \(k\) colours exists exactly when \(\bigcap_i\gamma_iE\) is nonempty. In one direction restrict it to the common \(A\). Conversely choose a shared pattern and fix distinct names from a \(k\)-colour palette for all its blocks. On each copy an extending colouring exists up to names. Permute its entire palette to agree with the chosen names on \(A\), extending that correspondence arbitrarily on unused names. The colourings now agree pointwise on the overlap and give a colouring of the union.

Choose \(\gamma_1,\ldots,\gamma_t\) independently and uniformly in \(\Gamma\). For each fixed \(x\in O\) the probability that it lies in all the translated sets is \(\rho_O^t\), by orbit uniformity and independence of the *copies*. By linearity of expectation, the sum in (1) is the expected number of common patterns. An expectation below one forces a choice with zero common patterns. The union requires at least \(k+1\) colours, and adding its vertices successively gives an induced subgraph requiring exactly \(k+1\) colours.

The existence test without an order budget is exact for this construction. Some finite list of twists forces more than \(k\) colours if and only if no orbit \(O\) is contained in \(E\). An orbit contained in \(E\) survives every twist. If every orbit contains a pattern outside \(E\), the intersection of *all* the translated sets is empty, since every pattern can be moved outside \(E\). For a quantitative sufficient bound let \(0<\rho=\max_O\rho_O<1\). The sum in (1) is at most \(|E|\rho^{t-1}\), so it suffices that \((t-1)(-\log\rho)>\log|E|\).

For an order-minimizing \(B\), a putative jump \(h(k+1)>(1+\varepsilon)h(k)\) consequently forces \(\sum_O|O|\rho_O^t\ge1\) for every induced \(A\), every action above and every integer \(t\ge1\) with \((t-1)s\le\varepsilon h(k)\). A proof furnishing such data on bases of order \((1+o(1))h(k)\) with sum below one and \((t-1)s=o(h(k))\) would prove the upper-ratio condition.

## An obstruction and an example

If \(\chi(A)+\chi(B-V(A))\le k\), every pattern with \(\chi(A)\) blocks extends, by colouring the remaining vertices with a disjoint palette. Such patterns form a nonempty union of complete orbits. This applies whenever \(B\) is order-minimizing and the nonempty omitted set is independent, since then \(\chi(A)=k-1\). A trivial action also always has a full extendible orbit. These cases cannot certify an upper bound by (1).

For a small successful instance take \(k=2\), let \(B\) be the six-vertex path labelled \(1,\ldots,6\) in order, and choose \(A=\{1,3,6\}\). The common subgraph is independent, and its full automorphism group is the symmetric group on three letters. The connected path has one proper two-colouring up to names. Its restriction is the partition \(\{\{1,3\},\{6\}\}\), whose orbit has size three. For \(t=2\) the sum is \(1/3\). Choosing different singleton blocks on the two copies forces a triangle-free nonbipartite graph on nine vertices. This example illustrates the test, and does not attain the known five-vertex minimum.

A deterministic twist recovers the classical 11-vertex Grötzsch graph from two 8-vertex three-chromatic graphs. Label the five-cycle by the residues \(0,\ldots,4\) in cyclic order. In its Mycielski graph \(H\), label the clone of \(i\) by \(i+5\) and the apex by 10. Take
\[
 A=\{0,2,3,5,10\},\qquad L=\{1,6,7\},\qquad R=\{4,9,8\}.
\]
These sets partition the vertices, and there are no edges between \(L\) and \(R\). Reflection \(i\mapsto-i\) on the cycle and the corresponding clones interchanges \(L,R\), preserving \(A\) and transposing its vertices 2 and 3. The graph \(B=H[A\cup L]\) contains the five-cycle \(0,1,5,10,6,0\) and has the proper colour classes \(\{0,2,5,7\},\{1,3,10\},\{6\}\). The identity and the restricted reflection therefore glue two copies of this three-chromatic \(B\) into precisely \(H\). Its chromatic number is four by Mycielski's theorem, so these two specific translates of \(E\) have empty intersection. Here the deterministic intersection test gives the two-copy result directly.

For comparison, no twist of arbitrarily many copies of the five-vertex minimum three-chromatic graph can raise its chromatic number along a proper induced common subgraph. This holds for every odd cycle. Every proper two-colouring of a nonempty proper induced path-forest in the cycle extends to a three-colouring of the whole cycle. Indeed every path through the omitted vertices between prescribed endpoints has length at least two; any prescribed pair of endpoint colours can be connected along such a path using three colours. For length two choose a middle colour different from both endpoints, and for each longer path choose the neighbour of one endpoint first and apply induction. This also works when the two occurrences of an endpoint denote the same prescribed vertex. Thus the set of patterns using at most two colours is a nonempty union of full extendible orbits. The empty common subgraph has its single extendible pattern as well.

The common subgraph need not admit a useful action for an arbitrary near-minimum base. The degree bounds on the cheap-apex subgraphs give neither the necessary orbit deficits nor the claimed order budget for (1) at every index.
