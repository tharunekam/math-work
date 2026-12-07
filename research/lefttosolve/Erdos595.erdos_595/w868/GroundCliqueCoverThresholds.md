# Ground thresholds for countable clique-free edge covers

Fix a ground model of ZFC. For a ground simple graph \(A\) and a finite integer \(r\ge3\), write \(\mathcal C_r(A)\) if the edges of \(A\) have a countable cover by \(K_r\)-free subgraphs. A countable cover gives a colouring by choosing the first class containing each edge. A colouring with no monochromatic \(K_r\) gives such a cover.

The **threshold** \(\rho_r(A)\) is the least infinite ground cardinal \(\kappa\) for which adding \(\kappa\) Cohen reals forces \(\mathcal C_r(\check A)\). The same cardinal works for product random forcing. The following is a written proof. Lean verification is pending.

## A finite-prescription characterization

For infinite \(I\), let \(\operatorname{Fn}(I,2)\) consist of finite partial binary assignments, ordered by extension. It adds \(|I|\) Cohen reals since \(I\times\omega\cong I\). Then \(\rho_r(A)\le |I|\) exactly when the ground model admits maps
\[
e\longmapsto (n_e,p_e)\in\mathbb N\times\operatorname{Fn}(I,2)
\]
such that every \(K_r\) whose edges all have the same \(n_e\) contains two incompatible \(p_e\)'s.

Indeed, suppose the forcing gives a colouring avoiding monochromatic \(K_r\)'s. For each ground edge choose a finite condition \(p_e\) deciding its colour \(n_e\). If the prescriptions on a putative monochromatic clique were compatible, their finite union would force that clique monochromatic. Conversely, use disjoint coordinate columns to obtain countably many Cohen assignments \(x_j:I\to2\). Every ground finite prescription occurs in some column with Boolean value one. Given a forcing condition, choose a fresh column and extend the condition on the finitely many prescribed coordinates. Thus the top condition forces that every ground edge can be coloured by \((n_e,\min\{j:p_e\subseteq x_j\})\). On a monochromatic clique all prescriptions would lie in the same column, violating the ground condition.

The predicate is upward closed in \(|I|\) by embedding the coordinate set. The least cardinal exists. Taking \(|I|\ge\max(\aleph_0,|V(A)|)\) adds enough distinct reals to label the vertices. The first bit where two labels differ colours their edge into a bipartite graph. Weak homogeneity of the Cohen and random products decides each ground-parameter cover statement at the top whenever some condition forces it. The equality of the two forcing thresholds for fixed ground graphs follows from the same-coordinate cover-transfer theorem for finite clique targets. [Cohen–random cover transfer](CohenRandomTransfer.md)

## Exactly when a product adds an Erdős 595 witness

For every infinite ground cardinal \(\kappa\), a \(\kappa\)-coordinate Cohen or random product can force a \(K_4\)-free graph with no countable triangle-free edge cover if and only if some ground graph \(A\) satisfies
\[
                         \rho_4(A)\le\kappa<\rho_3(A).
\]

For the forward implication, strengthen a witnessing condition \(p\) to fix a ground ordinal vertex set for a relabelled graph name. Give each pair \(e\) the Boolean value \(B_e=p\wedge\|e\in G\|\), and put \(e\in A\) exactly when \(B_e>0\). The resulting name is empty outside \(p\) and is forced \(K_4\)-free everywhere. Below \(p\) it has no countable triangle-free cover. Hence \(p\) forces the latter assertion for its ground supergraph \(A\), and homogeneity gives \(\kappa<\rho_3(A)\).

Use countably many mutually generic copies of the given product. Their joint coordinate set still has size \(\kappa\). Each sampled graph is \(K_4\)-free in its own intermediate extension, and this finite-clique assertion persists in the full extension. For each fixed edge \(e\in A\), the event that all samples miss \(B_e\) has probability zero in the random product, since the first \(N\) samples miss it with probability \((1-\mu(B_e))^N\). In the Cohen product a fresh column can be extended by a finite condition below \(B_e\), giving density. For every ground edge the Boolean value of being covered is therefore one. Their ground-indexed meet is one, so the sampled graphs cover \(A\). This proves \(\rho_4(A)\le\kappa\).

Conversely take the countable \(K_4\)-free cover of \(A\) in the extension. If each member had a countable triangle-free cover, combining the covers would yield one for \(A\). Thus one member witnesses Erdős 595. A ground witness is equivalently a separation \(\rho_4(A)=\aleph_0<\rho_3(A)\). At countably many coordinates there are countably many finite prescriptions, so the ground label \((n_e,p_e)\) itself gives a countable \(K_r\)-free cover.

## Restrictions on a first separating cardinal

For every countable edge union on a common vertex set,
\[
\rho_r\!\left(\bigcup_{n<\omega} A_n\right)=\sup_{n<\omega}\rho_r(A_n).
\]
Restriction gives one inequality. For the other, embed all coordinate sets into one of the supremum size, assign each edge to its first subgraph, and include the subgraph index in its natural-number label.

Suppose the ground has no witness but one of these products adds one. Let \(\kappa_*\) be the least separating cardinal over all ground graphs, and choose a separator \(A\) there. Necessarily \(\rho_4(A)=\kappa_*\). If \(\operatorname{cf}(\kappa_*)=\omega\) and \(\kappa_*>\aleph_0\), exhaust the coordinates by increasing sets \(I_n\) of infinite size \(<\kappa_*\). Partition the edges of \(A\) according to the first \(I_n\) containing their entire finite four-clique prescription. Each part \(A_n\) satisfies \(\rho_4(A_n)\le|I_n|\). The union formula and \(\rho_3(A)>\kappa_*\) give some \(n\) with \(\rho_3(A_n)>\kappa_*\). This yields a smaller separating cardinal, a contradiction. Consequently \(\operatorname{cf}(\kappa_*)>\omega\).

There is also a coordinate compression within any single prescription system. Join two coordinates in a graph \(D\) if some individual prescription gives them opposite bits. A proper colouring \(h:I\to J\) permits each \(p_e\) to descend to a finite function on \(J\). A conflicting pair of edge prescriptions retains its conflict at the image of the shared coordinate. Hence \(\rho_r(A)\le\max(\aleph_0,\chi(D))\). A presentation at \(|I|=\rho_r(A)>\aleph_0\) must have \(\chi(D)=|I|\).

For an infinite \(\kappa\), put \(\mu=\min\{\lambda\ge\aleph_0:\kappa\le2^\lambda\}\). Embed the coordinates into \(2^\mu\). On any finite list of different coordinates, finitely many positions of their images separate the list. The Boolean tables on all such finite position sets give a family of \(\mu\) ground assignments realizing every finite prescription. Using the table index in place of a generic column shows that \(\rho_r(A)\le\kappa\) gives a ground cover of \(A\) by at most \(\mu\) many \(K_r\)-free graphs. If the ground has no witness, every member of the resulting \(K_4\)-free cover of a separator has a ground countable triangle-free cover. Thus the least size of a ground triangle-free cover of \(A\) is greater than \(\aleph_0\) and at most \(\mu\). In particular \(\kappa_*>2^{\aleph_0}\). Under GCH a first separator at \(\aleph_2\) has ground triangle-free and tetrahedron-free cover sizes both equal to \(\aleph_1\). A countable ground tetrahedron-free cover would already yield a ground witness. In the extension its triangle-free cover size remains \(\aleph_1\) and its tetrahedron-free cover size becomes \(\aleph_0\). For each fixed finite palette, a ground clique hypergraph is colourable precisely when all its finite subhypergraphs are, by compactness of the product of the finite palette. Thus a forcing extension cannot introduce the first cover with any fixed finite number of colours.

## Complete graphs

For every ground cardinal \(\lambda\) and finite \(r\ge3\),
\[
\rho_r(K_\lambda)=\min\{\kappa\ge\aleph_0:\lambda\le(\kappa^{\aleph_0})^{\rm ground}\}.
\]
Both products preserve cardinals by the countable chain condition and force the continuum to equal the ground cardinal \(\kappa^{\aleph_0}\). For the upper bound on the continuum, Cohen names for reals use countable antichains of finite conditions. Random names are countable sequences of measure-algebra values, each represented modulo null sets on countably many coordinates. For the lower bound the generic columns give \(\kappa\) distinct reals, whose countable sequences code reals and include codes for all ground \(\omega\)-sequences from \(\kappa\). At most continuum many vertices admit the bipartite colouring by the first differing bit. Above the continuum the Erdős–Rado relation \((2^{\aleph_0})^+\to(\aleph_1)^2_{\aleph_0}\) forces a monochromatic \(K_r\). Thus all finite clique thresholds of a complete graph agree. A ground proper vertex colouring of any graph \(A\) by at most \((\kappa^{\aleph_0})^{\rm ground}\) colours also induces this bipartite edge cover in the extension. Every separator at \(\kappa\) therefore has ground vertex chromatic number greater than \((\kappa^{\aleph_0})^{\rm ground}\). [Erdős and Rado, *A partition calculus in set theory* (1956)](https://www.renyi.hu/~p_erdos/1956-02.pdf)

The remaining construction problem is to find a ground graph with a strict gap between its four-clique and three-clique thresholds, or to establish that a proposed graph has the required gap. No such graph is produced here.
