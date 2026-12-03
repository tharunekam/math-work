# Full twists of isolated five-cycles at every chromatic index

Write \(n=h(k)\) and let \(G\) be any minimum-order triangle-free \(k\)-chromatic graph. For all sufficiently large \(k\), there are at least \(\lfloor k/11\rfloor\) pairwise vertex-disjoint, pairwise anticomplete induced five-cycles in \(G\), all of whose vertices have degree in \(G\) at most \(16n/k\). Here “anticomplete” means no edge joins different cycles.

For any \(r\) of those cycles, keep their union \(D\) in a shared induced subgraph \(A\), along with every vertex having no neighbor in \(D\). Delete from \(A\) just the external neighborhood \(S=N_G(D)\setminus D\), so \(A=G-S\). Then the cycles are components of \(A\) and

\[
 |S|\le 80rn/k,\qquad \chi(G-N_G[D])\ge k-5r.
\]

All permutations of the cycles and all dihedral automorphisms inside each cycle act on \(A\) while fixing its other vertices. Glue a copy of the entire \(G\) through \(A\) for **each** element of this group. The triangle-free union has order at most

\[
 n + (10^r r!-1)\,80rn/k.
\]

Thus, for every fixed \(0<c<1\), the full family of twists for \(r=\lfloor c\log k/\log\log k\rfloor\) costs \(o(h(k))\) extra vertices, at **every** sufficiently large index. This settles the order budget for an explicit family of nonbipartite supports on the minimum base itself. Whether the resulting graph can be made to require \(k+1\) colors uniformly remains open.

The compression below permits \(r=\lfloor(1-\delta)\log k/\log 11\rfloor\) for every fixed \(0<\delta<1\), still allowing the full group of \(10^r r!\) twists. Its additional edges can impose coloring constraints beyond the full-orbit test.

## An elementary coloring bound for odd girth at least seven

Let \(J\) be an \(m\)-vertex graph with no triangle and no five-cycle. Each ball of radius at most two is bipartite, also in every induced subgraph. A breadth-first layering from its center gives a bipartition by parity. An edge between same-parity vertices of the ball would produce an odd closed walk of length at most five from their two paths to the center. Such a walk contains an odd cycle of length at most five.

In the current nonempty residual graph choose a center, and let \(B_i\) be its closed ball of radius \(i\). Since \(|B_0|=1\) and \(|B_3|\le m\), there is some \(i\in\{0,1,2\}\) with \(|B_{i+1}|\le m^{1/3}|B_i|\). Keep the larger independent side of \(B_i\) and remove \(B_{i+1}\). No kept vertex has a neighbor left behind at this step. Repetition produces an independent set of size at least \(m^{2/3}/2\), by summing \(|B_i|/2\ge |B_{i+1}|/(2m^{1/3})\) over the disjoint removed sets.

Apply this bound afresh to every induced graph of positive residual order \(j\). Removing an independent set of size \(t\ge j^{2/3}/2\) decreases the cube root of the order by at least \(t/(3j^{2/3})\ge 1/6\). This follows by factoring \(j-(j-t)\) as a difference of cubes. One new color for each removed independent set therefore proves

\[
 \chi(J)\le 6m^{1/3}.
\]

## Packing cycles of low original degree

Use the established high-degree bound from the preceding round. For a minimum graph of order \(n=h(k)\), the vertices of degree at least \(16n/k\) induce a graph of chromatic number at most

\[
  \left(\frac{1+\log 16}{8}+o(1)\right)k.
\]

The coefficient is below \(1/2\). Thus the remaining low-degree vertices induce a graph \(L\) of chromatic number at least \(k/2\) for all sufficiently large \(k\), uniformly over the choice of minimum graph. Also \(n=O(k^2\log k)\), so \(6n^{1/3}=o(k)\). These are the two previously proved or sourced inputs from \(\texttt{math_resume_round2/analysis/UNIFORM_OPTIMAL_COVER.md}\).

While the remaining subgraph of \(L\) contains a five-cycle, select one and remove its closed neighborhood within the remaining graph. It is induced since a chord would create a triangle. The removed vertices are covered by the five open neighborhoods of the cycle vertices, as each cycle vertex has a cycle neighbor. Each neighborhood is independent. A union of five independent sets has a coloring with at most five colors, by assigning each of its vertices to one set containing it. Subsequent cycles have neither common vertices nor edges to earlier cycles. If \(p\) cycles have been chosen when the process stops, the remaining graph has no triangle and no five-cycle. Hence

\[
 k/2\le\chi(L)\le5p+6n^{1/3}.
\]

This gives \(p\ge (1/10-o(1))k\), in particular \(p\ge\lfloor k/11\rfloor\) eventually. The degree assertion is in the original graph \(G\), since the low-degree set was selected there. The sum of these original degrees bounds \(|S|\) for any chosen \(r\) cycles. The full closed neighborhood of their union in \(G\) is covered by \(5r\) independent open neighborhoods, proving the lower bound on the chromatic number outside it.

## The remaining coloring condition

Let \(\Gamma\) be the group of the stated \(10^r r!\) automorphisms of \(A\). The group can rotate or reflect each of the \(r\) cycles independently and permute the cycles arbitrarily, after fixing cyclic labels on each. It fixes \(A-D\) pointwise. The glued union has exactly \(|A|+|\Gamma||S|=n+(|\Gamma|-1)|S|\) vertices. Its triangles would have to lie in a single copy, since there are no edges between the nonshared vertices of different copies.

Record the restrictions to \(A\) of the \(k\)-colorings of \(G\) as partitions into at most \(k\) independent classes, up to names of palette colors, and denote this set of patterns by \(E\). A \(k\)-coloring of the full union exists exactly when \(E\) contains a whole \(\Gamma\)-orbit of proper \(k\)-coloring patterns of \(A\). Any shared partition extends over a twisted copy precisely when it belongs to the corresponding translate of \(E\). After permuting names on individual copies, common partitions glue to labeled colorings. An element is in every translated set if and only if its orbit is contained in \(E\).

For \(r=\lfloor c\log k/\log\log k\rfloor\), the elementary bound \(r!\le r^r\) gives

\[
 \log(r10^r r!)\le \log r+r\log 10+r\log r
                   \le (c+o(1))\log k.
\]

So the excess order is \(O(nk^{c-1+o(1)})=o(n)\), uniformly. Smaller positive \(r\) satisfy the same budget. If, for every sufficiently large \(k\), some choice of \(G\) and cycles within this budget has **no** full extendible orbit, the construction gives \(h(k+1)\le (1+o(1))h(k)\). The extraction of an induced subgraph of exact chromatic number \(k+1\) follows by adding vertices one at a time to any graph whose chromatic number is greater than \(k\).

Conversely, at any fixed proportional jump \(h(k+1)>(1+\varepsilon)h(k)\) with \(k\) sufficiently large relative to \(c,\varepsilon\), every eligible choice in every such minimizing graph has a full extendible orbit, simultaneously for all \(1\le r\le\lfloor c\log k/\log\log k\rfloor\). This is a uniform restriction on the extensions of colorings around cheap five-cycles. It does not show that the restriction ever fails.

## Compressing the simultaneous twists

The following construction works for any finite triangle-free base \(G\), induced core \(A\), and group \(\Gamma\le\operatorname{Aut}(A)\). Write \(S=V(G)\setminus V(A)\). For \(y\in S\) let \(\mathcal I_y=\{\gamma(N_G(y)\cap A):\gamma\in\Gamma\}\), where \(A\) in a set intersection denotes its vertex set. Construct \(H\) on the core \(A\) and vertices \(y_I\), one for every \(y\in S\) and \(I\in\mathcal I_y\). Keep the edges of \(A\), and give \(y_I\) exactly the neighbors \(I\) in \(A\). Put an edge between \(y_I\) and \(z_J\) precisely when \(yz\in E(G)\) and \(I\cap J=\varnothing\).

The graph \(H\) is triangle-free. A triangle with two core vertices would use an edge inside some \(I\), but all these sets are independent. A triangle with one core vertex would require \(I\cap J\ne\varnothing\) for a joined pair. A triangle with no core vertices would project to a triangle on three distinct original hosts in \(G[S]\). Triangles wholly in \(A\) are excluded because \(G\) is triangle-free.

For each \(\gamma\), send the core through \(\gamma\) and map \(y\in S\) to \(y_{\gamma(N_G(y)\cap A)}\). This embeds a copy of \(G\) in \(H\). In particular, if \(yz\) is an old edge, then their core neighborhoods are disjoint, so their simultaneous images receive an edge. The common-core restrictions required by all twists persist in \(H\). Equivalently the uncompressed union maps homomorphically to \(H\), via identifications inside each same-host group. Therefore a \(k\)-coloring of \(H\) implies a full extendible orbit. The converse does not follow from the map, since colors on identified vertices must agree and the edge rule may add constraints. A \(k\)-coloring of \(H\) is equivalently a labeling of \(A\) together with one color \(b(y,I)\) absent from the colors on \(I\), such that \(b(y,I)\ne b(z,J)\) for every prescribed patch edge. This gives a finite, exact test for the compressed graph itself.

The order is

\[
 |H|=|A|+\sum_{y\in S}|\mathcal I_y|.
\]

For \(D\) consisting of \(r\) isolated five-cycles, the whole group fixes \(A-D\) pointwise. An independent subset of one labeled five-cycle is empty, one of five singletons, or one of five nonadjacent pairs. Its 11 possibilities bound the number of choices on each cycle, even when the group can permute all cycles. Hence \(|\mathcal I_y|\le 11^r\) for every host and

\[
 |H|\le n+(11^r-1)80rn/k.
\]

For all \(1\le r\le (1-\delta)\log k/\log 11\) and fixed \(0<\delta<1\), the excess fraction is \(O((\log k)k^{-\delta})\). At a fixed proportional jump and sufficiently large \(k\), **every** such graph \(H\) built from a minimum base and a stated choice of low-degree cycles must therefore be \(k\)-colorable. This forces not only an extendible orbit for the group but also a simultaneous choice of colors for all neighborhood images satisfying the displayed finite test. A uniform counterexample to this consistency condition within the budget would prove the upper-ratio assertion.

## A shared coloring across many single-cycle tests

For one cycle \(C\) of the packing, mark the identity embedding of \(G\) in its compressed graph \(H_C\). This copy is induced by the edge rule. The circle neighborhood of each patch vertex has fixed positive size, either one or two. In either case there are only five orbit images, since the only two-vertex independent subsets of \(C_5\) are its five nonadjacent pairs. Therefore \(|H_C|-n\le 4|S_C|\le 320n/k\), where \(S_C=N_G(C)\setminus C\).

For any \(m\) selected cycles, glue their graphs \(H_C\) along the marked copy of the **whole** \(G\), retaining separate nonshared vertices and no edges between those from different pieces. This graph is triangle-free, and its order is at most \(n+320mn/k\). It admits a \(k\)-coloring precisely when one labeled \(k\)-coloring of \(G\) extends to every selected \(H_C\). Necessity follows by restriction, and sufficiency by gluing the chosen extensions along their identical values on \(G\). Thus an incompatible family of \(m=o(k)\) such tests at every sufficiently large index would also prove the upper-ratio assertion. At an index with \(h(k+1)>(1+\varepsilon)n\), every selected family of at most \(\lfloor\varepsilon k/320\rfloor\) tests from the packing must have a single common base coloring. This tests many individual patches with joint agreement on the entire base. It does not impose arbitrary simultaneous permutations of their cycles.

## A restriction when there is only one mobile five-cycle

Suppose \(k\ge 4\), \(D\) is one of the selected cycles, and \(G-D\) can be colored with at most \(k-2\) colors. Such a choice makes the compressed \(H\) \(k\)-colorable. Color \(G-D\) from that palette and choose one palette color \(a\). Retain the other \(k-3\) colors on all their vertices and their copies. Use the three reserved colors, \(a\) and two new ones, to color \(D\) properly. Every \(a\)-colored vertex or copy outside \(D\) sees at most two vertices of \(D\), since its neighbors there form an independent set in the five-cycle. It can take an available reserved color. Previously \(a\)-colored vertices and their copies form an independent set: off the shared \(D\), projection to \(G-D\) is a graph homomorphism, because \(A-D\) is fixed pointwise. This verifies every edge. Thus success for the single-cycle test on a vertex-critical base requires \(\chi(G-D)=k-1\). The same recoloring, without duplication, shows that deleting any induced five-cycle from a triangle-free graph of chromatic number \(k\ge4\) costs at most two colors. Indeed if the remainder had at most \(k-3\) colors, reserving one of them and using two new ones would color the graph with \(k-1\) colors.

## A finite check on the four-chromatic minimum

The script \(\texttt{probe_compressed_pentagons.py}\) builds the new compression for each single mobile five-cycle of the Grötzsch graph \(M(C_5)\). Its original cycle vertices are \(0,\ldots,4\), the corresponding clones are \(5,\ldots,9\), and the apex is \(10\). Under the original dihedral action there are six orbits of cycles. For each representative the script directly checks triangle-freeness and all ten induced embeddings of \(M(C_5)\), finds a four-coloring, and verifies its colors on every edge. Since \(M(C_5)\) embeds, the chromatic number of each target is exactly four.

| Cycle in cyclic order | Orbit size | Compressed order | Compressed edges |
|---|---:|---:|---:|
| \(0,1,2,3,4\) | 1 | 31 | 80 |
| \(0,1,2,3,9\) | 5 | 35 | 150 |
| \(0,1,7,3,9\) | 5 | 31 | 120 |
| \(0,1,5,10,6\) | 5 | 31 | 100 |
| \(0,1,5,10,9\) | 10 | 35 | 150 |
| \(0,1,7,10,9\) | 5 | 35 | 150 |

A single labeled coloring of the original \(M(C_5)\) extends to **all 31** compressed tests, including cycles related by symmetry when the original vertex labels stay fixed. The coloring in order \(0,\ldots,10\) is

\[
 (0,1,0,1,2,\ 0,1,0,1,2,\ 3).
\]

The replay \(\texttt{probe_joint_groetzsch.py}\) enumerates all 31 cycles, embeds their marked original graphs, and checks the explicit color vector for every vertex of every compressed graph. The vectors are in \(\texttt{JOINT_GROETZSCH_COLORINGS.json}\). Each uses only the four displayed colors, agrees with the listed base values at all 11 marked vertices, and assigns distinct colors across every compressed edge. Thus the whole-base amalgamation for all 31 probes also has chromatic number exactly four.
