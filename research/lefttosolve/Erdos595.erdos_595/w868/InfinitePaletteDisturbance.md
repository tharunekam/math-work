# A one-vertex extension that requires changing infinitely many old colours

Let \(H\) be an induced subgraph of a graph \(G\). A colouring of edges is *safe* if no triangle is monochromatic. For an old colouring \(c:E(H)\to\omega\) and \(S\subseteq\omega\), call a colouring \(d:E(G)\to\omega\) an *\(S\)-confined modification* of \(c\) if, for every old edge \(e\),
\[
d(e)=c(e)\quad\text{or}\quad c(e),d(e)\in S.
\]
Thus the old edge class of each colour outside \(S\) stays exactly fixed. The new edges may receive any colour. A vertex's palette is the set of colours it sees on its incident edges.

**Theorem.** There are a \(K_4\)-free graph \(G\), one vertex \(z\), and a safe colouring \(c\) of \(H=G-z\) with the following property. For every \(S\subseteq\omega\), a safe \(S\)-confined modification on \(G\) exists if and only if \(S\) is infinite. Every old vertex has palette \(\omega\) under \(c\). For every infinite \(S\), a modification can keep this exact palette at every old vertex and give \(z\) palette \(\omega\) as well. For finite \(S\), the failure already holds without any palette-preservation requirement. The least possible cardinality of such a graph is \(\aleph_1\).

## A triangle-free labelled graph that tolerates finite vertex tags

Put \(\mathfrak c=2^{\aleph_0}\). Take a triangle-free graph \(I\) of chromatic number greater than \(2^{\mathfrak c}\). For a direct choice use the shift graph on increasing pairs \((\alpha,\beta)\) from \(\lambda=(2^{2^{\mathfrak c}})^+\), joining \((\alpha,\beta)\) to \((\beta,\gamma)\) for \(\alpha<\beta<\gamma\). In a triangle the least pair in lexicographic order would have two later neighbours with the same first coordinate, which are nonadjacent. For any proper colouring \(q\) of its vertices, the sets \(A_\beta=\{q(\alpha,\beta):\alpha<\beta\}\) are pairwise distinct. For \(\alpha<\beta\), the colour \(q(\alpha,\beta)\) belongs to \(A_\beta\) and differs from every element of \(A_\alpha\). A palette of size \(2^{\mathfrak c}\) would yield at most \(2^{2^{\mathfrak c}}\) such sets.

Let \(D\) be countably infinite and fix a bijection \(h:\omega\to D\). Give \(B\) vertices \((i,r)\) with \(i\in V(I)\) and \(r\in\omega^\omega\). Join \((i,r)\) to \((j,s)\) exactly when \(ij\) is an edge of \(I\) and \(r\ne s\). Label that edge with \(\ell=h(\min\{n:r(n)\ne s(n)\})\). Projection to \(I\) makes \(B\) triangle-free.

For every \(g:V(B)\to D\) and every map \(t:V(B)\to W\) into a finite nonempty set, there is an edge \(bb'\) of \(B\) with
\[
g(b)=g(b')=\ell(bb'),\qquad t(b)=t(b').
\]
Indeed, the complete joint profile \(r\mapsto (g(i,r),t(i,r))\) takes at most \(2^{\mathfrak c}\) distinct values as a function of \(i\). Two adjacent \(i,j\) have the same profile. Suppose this profile supplies no desired pair. Fix \(n\), a prefix \(s\) of length \(n\), and a tag \(w\). Among extensions of \(s\) assigned the pair \((h(n),w)\), at most one value occurs at the next digit. Otherwise two such extensions on the two adjacent index vertices would have first difference \(n\). Recursively construct a word whose next digit avoids the finitely many values specified by the tags at its current prefix. When that word receives its profile label \((h(n),w)\), its own \(n\)-th digit contradicts the choice.

There is a shorter construction from any already available untagged bad labelling \(q:E(B)\to\omega\). Its defining property says that every \(a:V(B)\to\omega\) has an edge \(bb'\) with \(a(b)=a(b')=q(bb')\). Fix a bijection \(e:\omega\times\omega\to\omega\) and an injection \(\iota:W\to\omega\). Put
\[
\ell(bb')=h(\pi_1(e^{-1}(q(bb')))).
\]
Apply the untagged property to \(a(b)=e(h^{-1}(g(b)),\iota(t(b)))\). On its witnessing edge the injectivity of \(e\) and \(\iota\) gives both required equalities. A single \(\ell\) even handles all countable tag sets, with the chosen injection used only in the test. The ordinary Lean theorem \(\texttt{W868.HistoryEdgeLists.exists_fixed_bad_rim}\) supplies the untagged input by an oriented lookup on rows. [FixedBadRim.lean](../../../math-fleet/workers/w868/experiments/FixedBadRim.lean).

## Forcing an unchanged colour outside each finite set

Fix a nonempty finite \(F\subseteq\omega\) and put \(k=|F|\). Choose a finite \(K_4\)-free graph \(J\) of smallest vertex count such that every \(k\)-colouring of its edges has a monochromatic triangle. For \(k=1\) one can take \(K_3\). For \(k\ge2\) existence is the finite edge-Ramsey theorem of Nešetřil and Rödl applied to \(K_3\). Fix any \(v\in J\), and put \(W=N_J(v)\). The graph \(J-v\) has a safe \(F\)-colouring by minimality. The set \(W\) is nonempty, since an isolated \(v\) could be deleted while retaining the Ramsey property. Its induced graph is triangle-free since \(J\) is \(K_4\)-free. [Nešetřil and Rödl, *The Ramsey property for graphs with forbidden complete subgraphs*, JCT B 20 (1976), 243–249](https://doi.org/10.1016/0095-8956(76)90015-0).

Use the labelled graph \(B\) above with \(D=\omega\setminus F\). At each \(b\in B\), place a disjoint copy of \(J-v\), coloured with the fixed safe \(F\)-colouring. For every \(bb'\in E(B)\) and \(w\in W\), join the two copies of \(w\) and colour that edge \(\ell(bb')\). Add no further edges between copies. Join a new vertex \(z\) to all copies of every \(w\in W\).

Inside the old graph, a triangle cannot meet exactly two sites. A vertex in one site has at most one neighbour in the other. A triangle meeting three sites would project to a triangle of \(B\). Thus every old triangle lies inside one copy and is safely coloured. Every old four-clique would likewise lie inside one \(K_4\)-free copy. The neighbourhood of \(z\) has no triangle. A triangle inside one site would be a triangle on \(W\), and a triangle meeting multiple sites has just been excluded. This proves \(K_4\)-freeness after adding \(z\).

Suppose that a safe \(F\)-confined modification exists. At a given site every old internal edge still has colour in \(F\). If all the spokes to this site also have colours in \(F\), the site together with \(z\) supplies a safe \(F\)-colouring of \(J\). Therefore at every \(b\) there is an escaping role \(w_b\in W\) for which the spoke has colour \(g(b)\notin F\). Apply the tagged result to \(g\) and \(b\mapsto w_b\). At the resulting adjacent sites the escaping roles agree and both spokes have the original label of the edge between their endpoints. This old edge is frozen because its colour lies outside \(F\). Together with \(z\) it forms a monochromatic triangle.

## One graph for all modifications

Take the disjoint union of the old graphs for all nonempty finite \(F\subseteq\omega\), using one common new vertex \(z\) joined as specified in each part. Add countably many distinct old vertices \(p_n\), each joined to \(z\) and otherwise isolated at this point. No triangle can meet different old parts. For each old vertex, including each \(p_n\), attach a private rooted tree with that vertex as root and with children indexed by \(\omega\) at every node. Give the edge to child \(n\) colour \(n\). None of the nonroot tree vertices is adjacent to \(z\). A tree edge is in no triangle. Every old vertex now sees every colour. The preceding finite obstruction persists on its original sites. An empty permitted set is included in the obstruction for any singleton, since enlarging the permitted set preserves every admissible modification.

Finally, fix infinite \(S\subseteq\omega\), take \(s\in S\) and an injection \(\sigma:S\to S\setminus\{s\}\). On the nonforest old edges rename the colours in \(S\) by \(\sigma\), keeping all other colours. This is an injective renaming on the entire old palette. Every old triangle still avoids monochromaticity. Leave all tree edges unchanged. Colour the new spokes in the original parts by \(s\) and put colour \(n\) on \(zp_n\). An apex triangle inside an original part has an old nonforest edge whose colour differs from \(s\). No edge \(zp_n\) belongs to a triangle. The trees preserve every old palette and the \(p_n\) give the full new palette.

## Least cardinality

A countable host cannot obstruct even an unchanged history. Give all spokes incident to \(z\) distinct colours. A new triangle then has two differently coloured spokes. If all old vertices already have full palettes, these assignments preserve them.

For the matching upper bound, take the untagged bad rim of size \(\aleph_1\) from the fixed-label construction. It uses Moore's rectangular colouring of \([\omega_1]^2\) and an Erdős–Rado triangle-free graph of size and chromatic number \(\aleph_1\). The tag-pairing argument above keeps its vertex set unchanged. Replacing each site by finitely many vertices for each of countably many finite sets \(F\), and adding the countable trees and spare vertices, leaves the size \(\aleph_1\). The elementary shift-and-digit construction proves the disturbance theorem independently at a larger cardinal. The sharp cardinal bound uses the two cited ZFC theorems. [FixedLabelUnrestrictedRim.md](FixedLabelUnrestrictedRim.md) · [Moore, Theorem 1.1](https://arxiv.org/abs/math/0501524) · [Komjáth and Shelah, introduction](https://shelah.logic.at/files/95727/303.pdf).

## Scope for coherent histories

This example separates every finite disturbance from every infinite one even with complete local palettes. There is also a general reason why an infinite disturbance budget is available whenever a one-apex extension is allowed to recolour its old history. Given any safe old colouring, a reserved \(s\) can be freed by the same injective renaming on all old edges, and every new spoke can then use \(s\). If the old local palettes must stay exactly fixed, extra witnesses such as the trees above may be needed. For a safely colourable extension with several new vertices, split an infinite \(S\) into two infinite sets, using the first for the renamed old \(S\)-colours and the second for a relabelling of a safe colouring on the new edges. Every mixed triangle containing an old edge is separated by these disjoint labels.

Consequently an obstruction for arbitrary edge colourings would need to control the histories actually induced across stages. This construction supplies a prescribed history with an exact disturbance threshold. The entire graph in the theorem has a safe countable colouring.
