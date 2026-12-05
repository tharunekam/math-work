# Classification of moving-edge sets with a bipartite matching formula

Fix a set \(F\) of moving edges of a cube, independently of the graph to be repaired. Suppose each square meets \(F\) in zero or two edges, and the graph \(J(F)\) joining the two moving edges of each affected square is bipartite. Then \(F\) admits the exact covered and unrestricted matching formulas of `corner_exchange.md`. The proof assigns an \(L\) or \(Z\) constraint according to the two frozen indicators on each affected face. In either optimization the number of indicator sites is \(|F|\).

**Classification.** Up to cube automorphisms and repetition in unchanging coordinates, there are exactly five nonempty such sets, on one, two, three, three and four essential coordinates respectively. One of the two three-coordinate sets and the four-coordinate set each have a translate consisting of precisely the other edges in their fiber. In particular one may cover four directions at a time using two successive matching optimizations in any dimension.

## A four-direction move given by parity tests

On four bits \(x_0,x_1,x_2,x_3\), take the boundary of the Boolean function
\[
 f(x)=(x_0+x_3)(x_1+x_2)+x_2+x_3 \pmod 2 .
\]
A moving edge is an edge at which \(f\) changes. Group the axes as \(A=\{0,3\}\), \(B=\{1,2\}\). At each vertex exactly one incident edge from each of \(A,B\) moves. Indeed the two Boolean derivatives in group \(A\) are \(x_1+x_2\) and \(1+x_1+x_2\), and the two in group \(B\) are \(x_0+x_3\) and \(1+x_0+x_3\).

Every square within a group has two opposite moving edges. In a square across groups, each pair of parallel edges has exactly one moving edge, since the other direction flips which edge of the group moves. Hence its two moving edges are adjacent. Repeat the pattern independently over all other coordinates. In a square involving one outside coordinate the moving edges, if present, are opposite.

Color each moving edge by the parity of its endpoint with \(f=1\), adding one mod two for edges in group \(B\). Opposite moving edges in an affected face have adjacent \(f=1\) endpoints and belong to the same group. For two adjacent moving edges, their \(f=1\) endpoints have the same parity, and their groups are different. Thus the coloring is a bipartition of \(J(F)\).

Translate by flipping coordinates 0 and 1. This reverses both group selection bits and exchanges \(F\) with its complement among all four fiber directions. The two moves partition the eligible edges. A covered optimal replacement on the first set followed by one on the translated set covers every face using at least one of the four directions. No previously covered face is lost. If \(L_t,R_t\) are computed with the currently frozen graph, the two-step loss is at most \(\sum_{t=1}^2(\nu(R_t)-\nu(L_t))\). Disjoint groups of four good directions therefore give a further choice of sweep in the partial-coverage density bound. Estimating the sum of the penalties remains necessary.

## Reduction to Boolean functions with sensitivity at most two

The even-intersection property on each face makes \(F\) the edge boundary of a Boolean function, unique up to complementation. Define the value at a vertex to be the parity of the number of moving edges on a monotone path from zero. Two monotone paths are related by adjacent swaps of coordinate flips, each of which changes the path by a square with even moving-edge count. Appending a coordinate flip from its zero-bit endpoint gives exactly the required derivative on every edge.

Let a coordinate be essential if it occurs in some moving edge. All other coordinates are irrelevant to the function, so the pattern repeats in them. Its incidence graph after repetition is the Cartesian product of its fiber incidence graph with the cube in the irrelevant directions. The two hypotheses also pass to a fixed-coordinate facet by restriction.

The sensitivity at a vertex is the number of incident moving edges. If three incident edges moved, each pair would lie in an affected square whose two moving edges are that pair. They would form a triangle in \(J(F)\). Thus the sensitivity is at most two at every vertex.

### Facet lemma

If a Boolean function depends on all \(d\ge2\) variables and has sensitivity at most two, some facet restriction depends on all of its \(d-1\) remaining variables.

For a direction \(j\), let \(V_j\) be the nonempty set of base sites in \(Q_{d-1}\) of its moving edges. Say coordinate \(i\ne j\) *fixes* \(V_j\) if every site in \(V_j\) has the same \(i\)-bit. For an edge at a site in \(V_j\), flipping such an \(i\) takes it out of \(V_j\). Since the face has even boundary, exactly one of the two \(i\)-edges at its endpoints moves. Each endpoint of the original \(j\)-edge already uses one unit of sensitivity. Hence at most two coordinates fix any given \(V_j\).

If the lemma fails, for each coordinate \(i\), fixing it to zero loses some other direction, and fixing it to one loses a different direction. Thus \(i\) fixes at least two of the \(V_j\). Counting the incidences both ways forces every \(V_j\) to be fixed by exactly two coordinates. Write them as \(a,b\). At every site in \(V_j\), flips in \(a,b\) already use the two available sensitivity slots at the endpoints of the moving edge. No other flip can leave \(V_j\), since doing so would again force one more moving edge. The subcube specified by the two fixed bits is connected, so \(V_j\) is the entire subcube.

Write \(D_j f(x)=f(x)+f(x+e_j)\) over \(\mathbb F_2\). For some bits \(A,B\) this gives
\[
 D_j f=[x_a=A][x_b=B].
\]
The derivatives commute. Since \(D_jD_a f=D_aD_j f=[x_b=B]\) and every first derivative is an indicator of two specified bits, necessarily \(D_a f=[x_j=C][x_b=B]\) for some \(C\). Similarly \(D_b f=[x_j=C'][x_a=A]\). Commuting \(D_a,D_b\) gives \(C=C'\). At \((x_a,x_b,x_j)=(A,B,C)\), all three derivatives equal one, contradicting the sensitivity bound. This proves the lemma.

## Finite enumeration and the dimension cutoff

For \(d\le4\), `face_templates.py` enumerates all Boolean truth tables with \(f(0)=0\), which removes complementation. It requires every axis to occur in the boundary, rejects any face with four moving edges, and tests bipartiteness of \(J(F)\) by graph coloring. It groups the survivors by coordinate permutations and vertex translations, normalizing again by complementation. Bit \(v\) of a representative is \(f(v)\), and variable 0 is the least-significant bit of \(v\).

| Essential axes | Truth-table representative | Moving edges | Labeled boundaries in orbit | Min and max sensitivity |
| ---: | --- | ---: | ---: | --- |
| 1 | `0x2` | 1 | 1 | 1, 1 |
| 2 | `0x2` | 2 | 4 | 0, 2 |
| 3 | `0x2e` | 6 | 12 | 1, 2 |
| 3 | `0x8e` | 6 | 4 | 0, 2 |
| 4 | `0x1bd8` | 16 | 12 | 2, 2 |

The one- and two-coordinate cases give the whole-direction and corner exchanges. The two three-coordinate cases correspond to the selector function (output chosen between two bits by a third bit, up to cube symmetries and complementation) and the three-bit majority function. Each has a six-cycle as its incidence graph. The four-coordinate function in the table is precisely the displayed parity formula.

A primitive pattern with five essential variables would, by the facet lemma, have a facet with four essential variables. The enumeration shows that its sensitivity is already two at *every* vertex of that facet. No edge in the fifth direction can then move: every such edge has an endpoint on the facet. This contradicts essentiality. For \(d>5\), repeated application of the lemma to facet restrictions would produce a five-variable primitive pattern. Thus the finite census exhausts every dimension.

To replay, run `python3 -B face_templates.py` and compare stdout with `face_templates.out`. The final Boolean in each output row tests whether flipping the first two bits translates the moving set to its fiber-edge complement. The results establish a dimension-independent classification for the two stated structural assumptions. The density limit and the canonical Lean root still require a quantitative repair-cost argument.
