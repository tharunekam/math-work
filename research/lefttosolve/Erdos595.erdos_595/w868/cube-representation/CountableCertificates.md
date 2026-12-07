# Countable coordinate certificates force a countable bipartite cover

Let \(I\) be any set and \(X=2^I\). Suppose \(G\) is a simple graph on all of \(X\). Say an edge \(xy\) has a **countable coordinate certificate** if there are countable \(A,B\subseteq I\) such that every \(x',y'\) agreeing with \(x\) on \(A\) and with \(y\) on \(B\) are adjacent. The certificates may depend on the whole edge.

**Theorem (ZFC).** If all edges have such certificates and \(G\) has no countably infinite clique, then \(\chi(G)\le 2^{\aleph_0}\), and its edges have a countable cover by bipartite subgraphs. The proper vertex colouring depends on a fixed set \(J\) of at most \(2^{\aleph_0}\) coordinates. In particular this holds for every \(K_4\)-free graph with \(G_\delta\) adjacency in the ordinary product topology on \(X^2\).

## Finding the common coordinates

Give \(X\) the topology whose basic open sets prescribe values on a countable subset of \(I\). A countable collection of neighbourhoods of a point has an open intersection. The edge certificate hypothesis says exactly that its ordered edge relation \(E\) is open in the square of this topology. Write \(\mathfrak c=2^{\aleph_0}\).

Start with \(J_0=\varnothing\). Given \(J_\alpha\) of size at most \(\mathfrak c\), consider all pairs \(p,q\) of countable partial binary assignments on \(J_\alpha\) such that \([p]\times[q]\) meets \(E\) on the full cube. For each such pair choose one nonempty basic rectangle inside \(E\cap([p]\times[q])\). Adjoin the two supports of each of the chosen rectangles to form \(J_{\alpha+1}\). Use unions at limits and put \(J=\bigcup_{\alpha<\omega_1}J_\alpha\). At each stage there are at most \(\mathfrak c\) prescriptions since \(\mathfrak c^{\aleph_0}=\mathfrak c\). Consequently \(|J|\le\mathfrak c\). Every countable subset of \(J\) lies in some \(J_\alpha\) since \(\omega_1\) is regular.

Write \(Y=2^J\) with the same countable-support topology and let \(\pi:X\to Y\) be restriction. It is open and onto. Put \(H=(\pi\times\pi)[E]\), initially a symmetric relation possibly having loops, and let \(D\) be the union on \(Y^2\) of the chosen rectangles restricted to \(J\). Then \(D\subseteq H\) is open and dense in \(H\), and \((\pi\times\pi)^{-1}D\subseteq E\). Indeed any nonempty basic rectangle meeting \(H\) uses only an earlier \(J_\alpha\), and the construction chose a subrectangle with its full inverse image in \(E\).

## Simultaneous lifting of all pair requirements

Suppose \(y_i\in Y\), indexed by any finite or countable set of slots, have \((y_i,y_j)\in H\) whenever \(i<j\). Repetitions are allowed. Openness gives a rectangle about each such pair contained in \(H\). Intersect at each slot the countably many assigned neighbourhoods and take a basic neighbourhood \(U_i\ni y_i\) inside the intersection. Then \(U_i\times U_j\subseteq H\) for \(i<j\).

Enumerate the slot pairs. At each step the current basic neighbourhoods in the two slots have product in \(H\), so their product meets \(D\). Shrink both to basic neighbourhoods whose product lies in \(D\), retaining every coordinate value fixed earlier. After all steps the union of the prescriptions at each slot is a compatible countable partial function. Extend each arbitrarily to \(z_i\in Y\), and then lift each \(z_i\) arbitrarily to \(X\). All the lifts are joined pairwise by \(E\). Irreflexivity ensures that the lifts at distinct slots are distinct. A projected loop would work in every slot. Thus \(H\) is irreflexive, omits a countable clique when \(G\) does, and omits each fixed finite clique omitted by \(G\). Restriction is a graph homomorphism to \(H\).

This construction only asserts the existence of a clique upstairs of the same size. The prescribed points \(y_i\) themselves need not lift to a clique.

## Colouring

Choose a dense \(Q\subseteq Y\) of size at most \(\mathfrak c\), for example the set of points with countable support. In the neighbourhood of each \(y\), choose a finite maximal clique \(S_y\) of members of \(Q\), allowing the empty clique. If no finite clique were maximal, recursion starting with the empty clique would give a countably infinite clique. Each fibre of \(y\mapsto S_y\) is independent. If adjacent \(y,z\) had the same clique \(S\), the open set \(N(y)\cap\bigcap_{s\in S}N(s)\) would contain \(z\), and therefore a member of \(Q\). Irreflexivity puts that member outside \(S\), while its adjacencies extend \(S\) in \(N(y)\), contradicting maximality. There are at most \(\mathfrak c\) finite subsets of \(Q\). Encode their colours as binary sequences on \(\mathbb N\). For each \(n\), the edges whose endpoints have unequal \(n\)-th bits form a bipartite graph. These graphs cover every edge.

Finally, if \(E=\bigcap_n O_n\) in the ordinary product topology, every edge belongs to a basic finite-support rectangle in each \(O_n\). The union of the prescribed coordinates yields a countable certificate for it. The same conclusion holds for any union of ordinary \(G_\delta\) edge sets since the certificates are local.

## Consequence for Erdős 595

Any full binary cube witness must have an edge that no countable coordinate inspection can certify. This applies even when the size of the cube, the dependence of the rule on its inputs, and the set of coordinates vary arbitrarily. The [token representation](Representation.md) shows that locally closed adjacency can represent the entire original problem. On a nonmetrizable cube a closed subset need not be a \(G_\delta\), so that representation is consistent with the restriction just proved. The separate [ordinary-open descent](../OpenProductGraphDescent.md) gives the stronger countable proper vertex colouring when finite inspections suffice.

The coordinate reduction and the countable-clique argument above are written proofs. The finite-clique colouring step has a separate strict Lean replay in `DenseCliqueColouring.lean`. Its five declarations and eight prerequisites passed the supplemental Lean 4.37.0-rc2 checker. The axiom reports and exact input are in `dense-colouring-supplemental.json` and `dense-colouring-input.lean`. Existence of an unconditional witness to Erdős 595 remains open.
