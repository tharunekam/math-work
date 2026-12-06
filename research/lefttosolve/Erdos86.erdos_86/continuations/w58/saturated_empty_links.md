# Empty links in saturated cube subgraphs

Let \(H\) be a spanning subgraph of the \(n\)-cube. Assume every geometric square contains 0, 1, or 3 retained edges, and adjoining any missing edge creates a square. Equivalently, every missing edge has a three-edge retained detour across a square.

**Theorem.** Every vertex on an empty square belongs to at least nine empty squares. If the minimum of nine is attained, the graph of incident empty-direction pairs at that vertex is \(K_{3,3}\). In dimensions at most nine, every square is nonempty.

## The direction graph at an empty corner

At a vertex \(x\), let \(L_x\) have one vertex for each direction used by an empty square at \(x\). Join \(i\) to \(j\) when their square is empty. Write \(b(x)=|E(L_x)|\).

Above an empty square, any transverse coordinate has at most two retained rungs. Indeed, a pair of adjacent retained rungs forces the edge joining their upper endpoints to be retained, while a pair with exactly one retained rung forces that upper edge to be absent. Three retained rungs would force exactly two edges on the upper square; four would force all four. Both totals are excluded.

Fix \(i\in L_x\) and set \(J=N_{L_x}(i)\). For every \(j\in J\), the parallel \(i\)-edge at \(x+e_j\) is missing. Choose a detour across coordinate \(r\) and draw \(j\to r\). The detour cannot use \(j\), since the original \(ij\)-square is empty. It uses the two \(r\)-rungs of the far \(i\)-edge; both near rungs must therefore be absent. The two upper \(j\)-edges are absent, each lying above a side having exactly one rung. The translated far \(i\)-edge is present by the detour. Hence the translated near \(i\)-edge is absent, since an upper square with those two \(i\)-edges would have exactly two edges. This gives an empty \(ir\)-square at \(x\), so \(r\in J\).

The \(r\)-edge at \(x+e_j\) is present, so \(jr\) is not an edge of \(L_x\). Moreover \(j\) and \(r\) cannot point to one another. Such arcs would put both outer edges of the \(jr\)-square in \(H\), while both edges at \(x\) are absent. It would have exactly two retained edges.

Consequently the complement of \(L_x[J]\) supports a loopless orientation with positive outdegree at every vertex and no pair of opposite arcs. It follows that \(|J|\ge3\). When \(|J|=3\), the chosen arcs must form a directed triangle, and all three pairs in \(J\) are nonedges of \(L_x\).

## Nine empty faces at every occupied corner

Every nonempty \(L_x\) has minimum degree at least three. If it had at most eight edges, it would have four or five vertices. Four vertices force \(K_4\), whose degree-three vertices have adjacent neighbors. Five vertices force eight edges and degree sequence \((4,3,3,3,3)\). Every degree-three vertex is adjacent to the universal vertex, so its neighborhood again contains an edge. Both cases contradict the preceding characterization. Thus \(b(x)\ge9\).

The same argument rules out every link on at most five vertices. For a five-vertex link, a degree-three vertex would need three mutually nonadjacent neighbors. Each of those neighbors would have degree at most two, a contradiction. Otherwise every vertex would have degree four and the link would be complete, leaving no available detour arc. Thus a nonempty link uses at least six missing directions.

If \(b(x)=9\), there must be exactly six vertices and the link is cubic. Its three neighbors at any vertex \(i\) are independent. Each needs two more neighbors, and only the remaining two vertices are available. This forces \(K_{3,3}\).

## Spectral consequence through the nine-cube

Let \(A\) be the symmetric signed cube adjacency with entry \(+1\) on retained edges and \(-1\) on missing edges. Let \(B\) join both pairs of opposite corners of every empty square. A two-step diagonal entry of \(A^2\) is \(n\). At distance two, the two path signs cancel on an odd square and add to two on an empty square. All other entries vanish. Thus
\[
A^2=nI+2B,\qquad AB=BA.
\]
Write \(t=A\mathbf1=2d_H-n\) and \(b=B\mathbf1\). On the support \(S=\{b>0\}\), ordinary saturation gives \(d_H\ge2\). If an empty corner had a single retained direction, the missing edges of its two square directions would need detours through that same direction. These require at least three transverse rungs. The six missing link directions also give \(d_H\le n-6\) on \(S\). Consequently existence of an empty face requires \(n\ge8\), and \(|t|\le n-4\) on \(S\).

Commutation gives \(Ab=Bt\), hence \(|Ab|\le(n-4)b\). Suppose \(B\ne0\), and let \(\rho\) be its spectral radius. Apply \((I+B)^k\) to this entrywise bound, commute with \(A\), and normalize by \((1+\rho)^k\). The nonnegative vectors \((I+B)^k b/(1+\rho)^k\) converge to a nonzero vector \(w\) in the top eigenspace of \(B\). Indeed \(b\) has positive inner product with a nonnegative top eigenvector, and every other distinct eigenvalue has strictly smaller shifted modulus. We obtain \(\|Aw\|_2\le(n-4)\|w\|_2\), so
\[
(n-4)^2\ge n+2\rho.
\]
The Rayleigh quotient of \(\mathbf1_S\) is the average of \(b(x)\) on \(S\), which is at least nine. Therefore \((n-4)^2\ge n+18\). This fails for \(n=8,9\), and smaller dimensions were excluded by the degree bounds. Ordinary saturation thus forces coverage through \(Q_9\).

The argument is analytic and uses no finite enumeration. The companion **saturated_empty_links.js** separately checks the necessary neighborhood-orientation condition on every labelled simple graph through six positive direction vertices. The only passing six-vertex graphs are the ten labelled \(K_{3,3}\) graphs. The independent **q8_saturated_no_two.md** gives an alternative equality and factor analysis for \(Q_8\), supported by its complete four-cube cycle/matching replay. Pinned Lean checking of these higher-dimensional arguments remains pending. Their hypotheses include both saturation and the 0/1/3 square condition.

## Persistence above a potential first example

If an example with an empty face exists in some dimension, copy it into both facets of the next cube and retain a new-axis rung over exactly one old parity class. Every mixed face has one rung and either zero or two old edges, giving total one or three. Every old missing edge keeps a detour. Every missing rung has a detour through a retained old neighbor, since ordinary saturation of a positive-dimensional graph rules out isolated vertices. Thus ordinary saturation and the empty-incidence multiset are preserved, the latter with doubled multiplicities. A first example, if it exists, would have dimension at least ten and would extend to all larger dimensions.
