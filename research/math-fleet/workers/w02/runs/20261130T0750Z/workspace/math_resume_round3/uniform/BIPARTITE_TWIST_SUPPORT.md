# A common coloring for twists supported on a bipartite set

Let \(B\) be a finite triangle-free graph of chromatic number \(k\ge2\). Let \(A\) be an induced subgraph and let \(D\subseteq V(A)\). Each element of a group \(\Gamma\le\operatorname{Aut}(A)\) fixes \(V(A)\setminus D\) pointwise and preserves \(D\). Given any list of elements of \(\Gamma\), glue copies of \(B\) through their induced copies of \(A\) by those automorphisms. Vertices outside the shared core belong to individual copies and receive no edges across copies. The union is triangle-free. It has a \(k\)-coloring if a single labeled coloring of the common \(A\) extends on each attached copy after its chosen twist.

## A two-color repair

Suppose \(B[D]\) admits a bipartition \(P,Q\) preserved as an unordered pair by \(\Gamma\). Write

\[
 M=\{v\in V(B)\setminus D:N_B(v)\cap P\ne\varnothing,\quad N_B(v)\cap Q\ne\varnothing\}.
\]

If \(B-D\) has a proper coloring \(c\) using a palette of \(k-1\) colors and some palette color \(a\) is absent on \(M\), then every such glued union has chromatic number exactly \(k\). Empty color classes are allowed.

To prove this, take a new color \(b\). An orientation means a choice of which part of \(D\) gets \(a\); the other gets \(b\). Starting with \(c\) outside \(D\), change to \(b\) each vertex of color \(a\) having a neighbor in the side assigned \(a\). The changed vertices are independent, since they started with one color. None sees the side assigned \(b\), by the hypothesis on \(M\). All old vertices retaining \(a\) avoid the side now assigned \(a\). These observations verify every possible edge, so either orientation gives a proper \(k\)-coloring of \(B\).

If all group elements preserve the sides individually, use the same orientation on every copy. The resulting colors on \(D\) are constant on the two sides, and all other vertices of \(A\) are fixed. If some group element interchanges the sides, every vertex of \(A-D\) which touches \(D\) in \(B\) belongs to \(M\). Indeed that vertex is fixed and its neighbors in \(A\) are permuted by the interchange. None of those vertices originally has color \(a\). Hence the two repaired colorings agree on \(A-D\), and on \(D\) differ only by interchanging the two sides. Use the orientation appropriate to each twist to obtain agreement on all of \(A\). One copy of \(B\) supplies the lower bound \(k\).

## Complete bipartite support and the cost on a near-minimum base

If \(B[D]\) is complete bipartite with two nonempty parts, then \(M\) is empty by triangle-freeness. Its bipartition is unique up to interchange since it is connected. Thus the sole coloring hypothesis is \(\chi(B-D)\le k-1\). For independent, nonempty \(D\), give it the fresh color throughout and use any \((k-1)\)-coloring of the rest. In particular both obstructions hold for any vertex-critical \(B\). For each \(u\in D\), \(B-D\) is an induced subgraph of \(B-u\), and the latter is \((k-1)\)-colorable by vertex-criticality. Every order-minimum \(B\) is vertex-critical, since otherwise vertex truncation after a deletion would produce a smaller exact witness.

There is also a necessary order cost. If the gluing raises chromatic number with independent or complete bipartite support \(D\), then \(B-D\) still has chromatic number \(k\), since it is an induced subgraph of \(B\) and the preceding argument excluded smaller values. Consequently

\[
 |D|\le |V(B)|-h(k).
\]

This concerns the support of the twists, inside the core. The copied patch is \(V(B)\setminus V(A)\); it need not have order \( |D| \). A larger support preserved by the group can be used even if some of its vertices are fixed. The proof makes no assumption about degrees out of \(A\) or about the number of copies.

## A complete bipartite support with missing cross edges

Suppose the bipartition of \(B[D]\) is preserved as an unordered pair by the group. Suppose that all missing cross pairs between \(P\) and \(Q\) contain one vertex \(d\in D\). Every vertex of \(M\) sees at least one vertex in each side, and those two neighbors must be nonadjacent by triangle-freeness. Thus every vertex of \(M\) is adjacent to \(d\). If \(B-u\) has a \((k-1)\)-coloring for some \(u\in D\setminus\{d\}\), take \(a\) to be the color of \(d\) in that coloring and restrict the coloring to \(B-D\). This gives the hypotheses of the repair. On a vertex-critical base this works for every \(u\in D\setminus\{d\}\). It applies, for example, if the twisting support is an induced four-vertex path. Its automatic bipartition is that of \(K_{2,2}\) with one cross edge removed.

More generally, it is enough to find a vertex \(d\in D\) adjacent to every member of \(M\), and a distinct \(u\in D\) with \(\chi(B-u)\le k-1\). If the group is known, the repair itself only needs the color-avoidance condition. Successful gluing on a vertex-critical base with such bipartite support therefore requires that for **every** \((k-1)\)-coloring of \(B-D\), the mixed external neighbors display **all** \(k-1\) colors. In particular there must be at least \(k-1\) mixed neighbors. Moreover their common neighborhood in \(D\) is empty when \(|D|\ge 2\). This is a necessary condition. It supplies no uniform positive construction.

## Sharpness of the base hypothesis for the two-vertex case

In the shared-core construction of the Grötzsch graph from the previous round, the base \(B\) consists of the vertices \(0,1,2,3,5,6,7,10\) of the Mycielski graph of the five-cycle. The shared core has vertices \(0,2,3,5,10\), and the twist exchanges precisely \(D=\{2,3\}\), an edge. The undeleted cycle \(0,1,5,10,6,0\) in \(B-D\) verifies \(\chi(B-D)\ge 3\); the previously displayed three-coloring of \(B\) gives equality. The two copies yield a four-chromatic graph. Thus even a single transposition of adjacent core vertices can succeed on a noncritical base, and the coloring hypothesis of the obstruction cannot simply be omitted.

The results are ordinary mathematical proofs. None establishes a bound of the form \(h(k+1)\le(1+o(1))h(k)\) or classifies all successful supports.
