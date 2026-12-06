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

Commutation gives \(Ab=Bt\), hence \(|Ab|\le(n-4)b\) coordinatewise. Every edge \(uv\) of \(B\) has \(b_u,b_v\ge9\), so
\[
2b_u b_v\ge9(b_u+b_v).
\]
Summing over the unordered edges of \(B\) gives \(b^\mathsf{T}Bb\ge9\sum_x b_x^2\), since \(b_x\) is the degree of \(x\) in \(B\). Therefore
\[
(n-4)^2\|b\|_2^2
 \ge \|Ab\|_2^2
 = n\|b\|_2^2+2b^\mathsf{T}Bb
 \ge (n+18)\|b\|_2^2.
\]
An empty face makes \(b\) nonzero. This would imply \((n-4)^2\ge n+18\), which fails for \(n=8,9\); smaller dimensions were excluded by the degree bounds. Ordinary saturation thus forces coverage through \(Q_9\). This proof uses only cube identities and finite sums.

The argument is analytic and uses no finite enumeration. The companion **saturated_empty_links.js** separately checks the necessary neighborhood-orientation condition on every labelled simple graph through six positive direction vertices. The only passing six-vertex graphs are the ten labelled \(K_{3,3}\) graphs. The independent **q8_saturated_no_two.md** gives an alternative equality and factor analysis for \(Q_8\), supported by its complete four-cube cycle/matching replay. Pinned Lean checking of these higher-dimensional arguments remains pending. Their hypotheses include both saturation and the 0/1/3 square condition.

## Persistence above a potential first example

If an example with an empty face exists in some dimension, copy it into both facets of the next cube and retain a new-axis rung over exactly one old parity class. Every mixed face has one rung and either zero or two old edges, giving total one or three. Every old missing edge keeps a detour. Every missing rung has a detour through a retained old neighbor, since ordinary saturation of a positive-dimensional graph rules out isolated vertices. Thus ordinary saturation and the empty-incidence multiset are preserved, the latter with doubled multiplicities. A first example, if it exists, would have dimension at least ten and would extend to all larger dimensions.

### Free edges on the boundary of an empty square

In the finite theorem through dimension nine it suffices to require a three-edge detour for the sides of empty squares. Indeed the empty-link orientation uses the detour of the opposite side of the *same* empty square. The two retained directions at its corner come from detours of its two incident sides. These are all uses of saturation in the degree and signed-energy proof. Thus every square-free cube graph of dimension at most nine, having only 0-, 1-, or 3-edge squares and at least one empty square, has a missing edge on an empty square that can be added without creating a full square. The resulting square counts need not stay in the 0/1/3 class.

This is encoded by `BoundarySaturated`, `no_empty_of_boundary_saturated` and its contrapositive `exists_free_boundary`. The ordinary saturation theorem is the direct specialization using `boundary_of_saturated`.

For any square-free graph in dimension $n\ge9$, let $v,z$ denote the fractions of its squares with zero and two edges. For a missing edge $e$ let $J_e$ consist of axes on which the square containing $e$ is empty and let $D_e$ consist of axes along which its other three sides give a detour. The two sets are disjoint. Write $J=|J_e|$ and $D=|D_e|$. Conditional on retaining $e$ in a uniform coordinate nine-face, the other eight directions form a uniform subset of the $n-1$ remaining axes. The probability that $e$ is simultaneously free and incident with an empty square *within the restriction* is exactly
$$
q_e=\frac{\binom{n-1-D}{8}-\binom{n-1-D-J}{8}}{\binom{n-1}{8}}.
$$
Set $q_e=0$ for retained edges. With the convention that out-of-range binomial coefficients vanish, the same formula with $8$ replaced by $m-1$ applies to every uniform coordinate $m$-face.

A nine-face containing any empty square has a two-edge square or a free boundary edge. The probability that a uniform nine-face contains an empty square is at least $v$, by first selecting a uniform two-face inside it. Bounding the probabilities of the two alternatives by their expected counts gives
$$
 v\le 4608z+2304\,\mathbb E_{e}q_e .
$$
The expectation is over all host edges. The factors are the counts of plane faces and edges in $Q_9$. Failing to see a detour on a nine-face does not rule out a detour on an axis outside it. This is a finite joint restriction on the empty and detour directions. It leaves the unrestricted density conjecture open.
