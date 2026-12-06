# Finite spectral checks when each square has zero, one or three edges

For a square-free $H\subseteq Q_n$, assume every coordinate square has $0$, $1$ or $3$ retained edges. Let $A_H$ have entry $+1$ on retained cube edges, $-1$ on missing cube edges, and zero on other pairs. The conjectural inequality under investigation is
$$
 u^\mathsf{T}A_Hu\le\sqrt n\,\|u\|_2^2\qquad(u\ge0).
$$
The finite work below proves it through dimension four, identifies a limitation of the switching-completion proof in dimension five, and exhausts a separate saturation condition through dimension six. The general cone inequality remains unresolved.

## Balanced completion and the cone inequality

On each cube edge in direction $i$ with lower endpoint $x$, put
$$
 \sigma_i(x)=(-1)^{x_0+\cdots+x_{i-1}}.
$$
The signed adjacency $C$ satisfies $C^2=nI$ by cancellation of its two paths across every square. If every retained cycle has positive product of these signs, there is a vertex potential $\tau_x\in\{\pm1\}$ with $\tau_x\sigma_{xy}\tau_y=+1$ on all retained edges. Build the potential along a spanning forest in each component. Positivity of cycle products proves consistency.

For $M=\operatorname{diag}(\tau)C\operatorname{diag}(\tau)$, one has $A_H\le M$ entrywise and $M^2=nI$. Therefore for $u\ge0$,
$$
 u^\mathsf{T}A_Hu\le u^\mathsf{T}Mu\le\sqrt n\,\|u\|_2^2.
$$
The last inequality also follows directly from Cauchy–Schwarz and $\|Mu\|_2^2=n\|u\|_2^2$.

The exhaustive enumeration found that every graph satisfying the square condition is balanced for $n\le4$.

| Dimension | Labelled graphs | Balanced graphs | Ordinarily saturated | Saturated with an empty square |
| --- | --- | --- | --- | --- |
| 1 | 2 | 2 | 1 | 0 |
| 2 | 9 | 9 | 4 | 0 |
| 3 | 195 | 195 | 32 | 0 |
| 4 | 89,081 | 89,081 | 2,984 | 0 |

Ordinary saturation means that every missing edge completes a retained square when inserted. The three-cube catalogue is a direct test of all $2^{12}$ edge subsets. Every four-cube graph has a unique pair of three-facets and an eight-bit rung mask. For each pair of the 195 allowed facets the checker tests all 256 rung masks. Every crossing square is checked with its exact total number of retained horizontal and rung edges. The potential is independently verified on every retained edge of every accepted graph.

## The first dimension allowing an unbalanced graph

In dimension five the axis-major mask
$$
 \mathtt{cb7140010180280c8d19}
$$
has 24 edges. The face histogram by retained edge count $0,1,2,3,4$ is $(18,45,0,17,0)$. Lower endpoints of each direction are indexed in increasing binary order, equivalently by deleting the direction bit. The retained vertex sequence
$$
0,8,9,25,27,11,15,31,30,22,23,21,20,16,0
$$
is a negative simple cycle of length fourteen in the signing above. The checker verifies each edge and the product. It also runs breadth-first search in the signed double cover from every vertex to its opposite sign copy, confirming that fourteen is the minimum negative cycle length. A shortest negative closed walk is simple, since splitting at a repeated vertex leaves a shorter negative part.

Thus this graph has no fully frustrated signed completion containing all its edges. Its ordinary saturation condition fails. The cone inequality on this graph has not been certified by this replay.

## No saturated empty square through dimension six

A separate constraint search proves that a square-free graph with no two-edge squares cannot be ordinarily saturated and have an empty square for $n\le6$. Dimensions at most four also follow from the exhaustive table.

Here is the symmetry used for dimension six. For an empty $ij$-square and an external axis $k$, let $S$ be the corners with a retained $k$-rung. If a side has two selected corners, its translated edge is forced present. If it has exactly one, its translated edge is forced absent. Three selected corners force the top square to have exactly two edges. Four force it to be full. Both are impossible. With two adjacent selected corners, the forced translated edge is the only top edge, since adding the opposite edge would create a two-edge square. Thus at most one side of the empty square can have a detour on axis $k$.

Under saturation all four sides have a detour, and their axes are distinct. Fix the first empty square by an isometry. In dimension six, relabel the four external axes as $2,3,4,5$ so each supplies the designated detour of one boundary edge. This accounts for every possible saturated example. In dimensions four and five the count of available axes already excludes the configuration.

The constraint checker starts with these prescribed bits. It repeatedly propagates the allowed square totals and the requirement of at least one three-edge witness for each assigned missing edge. When a square has a uniquely possible remaining total zero or full, all its unknown bits are forced. When a missing edge has just one potentially available witness square, that witness's other three edges are forced retained. An empty set of possibilities rejects the branch. Remaining choices are branched on both values. All searches terminate within the explicit limit.

| Dimension | Search nodes | Limit reached | Feasible |
| --- | --- | --- | --- |
| 4 | 15 | No | No |
| 5 | 471 | No | No |
| 6 | 133 | No | No |

The six-dimensional claim is exhaustive because the detour-axis normalization is exhaustive. No assertion about ordinary saturation in higher dimensions is supplied by this computation.

The same solver was also run with deterministic node limits in dimensions seven and eight, using the four normalized detours. Those runs reached their limits and returned no witness. Their outcomes are **UNKNOWN**.

| Dimension | Node limit | Nodes entered | Outcome |
| --- | --- | --- | --- |
| 7 | 10,000 | 10,001 | UNKNOWN |
| 8 | 5,000 | 5,001 | UNKNOWN |

The count includes the first call that detects the limit. These bounded runs appear in the executable and receipt, so they are reproducible. The full updated replay completed in approximately 26 seconds in the execution used for this checkpoint.

## Directed cycles among the empty axes

For a missing direction-$i$ edge $h$, let $J(h)$ be the axes of its incident empty squares and $D(h)$ the axes of its three-edge detours. Put an arc $j\to k$ when $j\in J(h)$ and $k\in D(h+j)$. The no-two condition makes this an oriented graph on $J(h)$, as proved in *empty_detour_orientation.md*. It can contain a directed cycle.

The four-dimensional mask $\mathtt{300c3068}$ consists of nine edges and has face histogram $(3,18,0,3,0)$. Take $h$ to be the direction-zero edge at vertex zero. Its empty axes are $1,2,3$, with exactly the arcs $1\to2$, $2\to3$, $3\to1$. Its retained graph is balanced. Adding one independent root detour in a fifth dimension gives mask $\mathtt{30030000c00300168}$, with twelve edges and histogram $(40,36,0,4,0)$. The directed cycle persists, and now $4\in D(h)$.

Both examples fail ordinary saturation. They establish that acyclicity of this local directed graph cannot supply the higher-dimensional saturation theorem. The replay checks the masks, every face, the switching potentials and the exact arc sets.


The cycle length is unbounded. For any $m\ge3$, take coordinates $0,1,\ldots,m$, put $\sigma(j)=j+1$ cyclically on $\{1,\ldots,m\}$, and retain, for each $j$, precisely the path
$$
 e_j\;\longleftrightarrow\;e_j+e_{\sigma(j)}
 \;\longleftrightarrow\;e_0+e_j+e_{\sigma(j)}
 \;\longleftrightarrow\;e_0+e_j.
$$
Here vertices are subsets of axes and addition is symmetric difference. The $m$ paths have disjoint vertex sets, since the cycle has no reverse arcs. In either facet perpendicular to coordinate zero, the retained transverse edges form a matching with exactly one edge of each direction. Consequently a square not using coordinate zero has at most one retained edge. A square using coordinate zero either contains the two copies of one transverse edge and exactly one vertical edge (three edges), or contains no transverse edge. In the latter case at most one vertical edge can be retained, since all retained vertical edges have transverse endpoints of Hamming weight two. This proves the no-two and square-free conditions in every dimension.

For the missing root edge $h=\{0,e_0\}$, all $m$ other axes lie in $J(h)$, and a translated root edge has a detour exactly when its two transverse labels are $j,\sigma(j)$. Thus its directed graph is precisely the directed $m$-cycle. The retained graph is a disjoint union of three-edge paths, and so is balanced. Its edge count is $3m$, with $m$ three-edge faces and $3m(m-1)$ one-edge faces.

An independent three-edge detour of $h$ along a new axis $m+1$ preserves the same cycle on $J(h)$ and gives $D(h)=\{m+1\}$. The additional retained transverse edge joins zero to the new singleton, so the matching argument and the vertical-weight argument still apply. There are $3(m+1)$ retained edges, $m+1$ three-edge faces and $3(m+1)m$ one-edge faces. Hence even a nonempty $D(h)$ imposes no universal bound on the directed girth of $J(h)$. These are sparse examples; they assert nothing about density-extremizing graphs.

The executable constructs both variants for every $3\le m\le8$, checks every square, verifies that the exact arc set is the intended directed cycle, checks the optional root detour, and recovers a switching potential. This is a finite replay of the all-dimensional construction above.


## Empty faces without isolated vertices

The preceding finite classification does not extend to a theorem that an empty square forces an isolated vertex. There is a six-dimensional counterexample with no isolated vertices. Let $K\subseteq Q_4$ be the graph with mask $\mathtt{e7dbe77e}$. Every vertex of $K$ has degree three and every square has three retained edges; its complement has degree one and one retained edge per square.

Write $Q_6=Q_2\times Q_4$. Retain no edges in the first two directions. In the fiber over an even old vertex place $K$, and over an odd old vertex place its complement. Every square in two old directions is empty. Every mixed square has one retained edge, since its two fiber edges have complementary statuses. Every fiber square has one or three edges. Thus this is a no-two square-free graph with degree one or three at every vertex.

In the stated axis-major convention the resulting mask is
$\mathtt{999669999969969999966999699999960000000000000000}$.
It has 64 edges, face histogram $(16,176,0,48,0)$, and 32 vertices of each degree one and three. It fails ordinary saturation. The executable verifies the fiber, constructs the full graph, and checks these statements directly.

This example still satisfies the conjectured cone inequality, with the stronger constant two. Its old-direction contributions are nonpositive on nonnegative vectors. The signed adjacency within each fiber is $\pm A_K$, and $A_K^2=4I$ because all its square products are negative. Summing the fiber spectral bounds therefore gives $u^\mathsf{T}A_Hu\le2\|u\|_2^2$.


The same example gives an exact limitation on a decomposition by the Perron spaces of the empty-diagonal graph. Let $C=A_K$, so $C^2=4I$ and $C\mathbf1=2\mathbf1$. Let $Q$ be the ordinary adjacency of $Q_2$, $D$ its parity diagonal, and $P$ the permutation flipping both old coordinates. Then
$$
 A_H=-Q\otimes I+D\otimes C,\qquad A_H^2=6I+2P\otimes I.
$$
The graph $B=P\otimes I$ is a disjoint union of edges. On its Perron eigenspace, consisting of functions constant on each opposite old-corner pair, the signed adjacency is
$$
 \begin{pmatrix}C&-2I\\-2I&-C\end{pmatrix},
$$
whose square is $8I$. The nonnegative vector $(\mathbf1,0)$ has Rayleigh quotient two in this space. Thus restricting to singular values larger than $\sqrt6$ can retain positive quadratic energy on the nonnegative cone. The replay verifies $A_H^2u=8u$ and $u^\mathsf{T}A_Hu=2\|u\|_2^2$ using integer arithmetic on all 64 vertices.


## Classification when each vertex meets at most one empty square

Suppose $H\subseteq Q_n$ has only zero-, one-, and three-edge squares, and each vertex belongs to at most one empty square. If an empty square exists, it forces $n\ge2$ and the following structure for a pair of directions $i,j$.

* The empty squares are precisely all $2^{n-2}$ squares parallel to $i,j$.
* All edges in directions $i,j$ are absent.
* On fixing those two bits, the four remaining facets are $K,K^c,K^c,K$, where every square of $K\subseteq Q_{n-2}$ has odd edge count.

To prove this, every three-cube has an even number of empty faces. Its six face-edge counts sum to twice its edge count; every nonempty face is odd, so the number of empty faces is even. Fix an empty square and one external axis. None of the four adjacent faces in this three-cube can be empty, since they share vertices with the chosen face. Its opposite face must therefore be empty. Iterating the external coordinate translations produces the full parallel family. Those faces cover every vertex, so the incidence assumption excludes every other empty square. In a mixed square using one of $i,j$, both edges in that old direction are absent; the square must now have one edge, which proves the alternating-complement assertion.

Consequently the edge density is exactly
$$
 p(H)=\frac{n-2}{2n},
$$
and the signed adjacency satisfies the stronger cone bound
$$
 u^\mathsf{T}A_Hu\le\sqrt{n-2}\,\|u\|_2^2
 \qquad(u\ge0).
$$
Indeed, the two absent directions contribute nonpositively to the quadratic form. The signed adjacency in each remaining facet squares to $(n-2)I$, since all its squares have negative sign product. Sum its spectral upper bounds over the four facets. The argument includes $n=2$, when the residual facets are points and the upper bound is zero.

The degree of the empty-diagonal graph $B$ at a vertex is exactly its number of incident empty squares. Thus this also classifies every nonempty case with $\Delta(B)\le1$. The isolate-free six-cube above belongs to this complete class.

The existing complete catalogues independently check the classification, including every absent old edge, every residual facet-complement identity and the exact edge count. The numbers of nonempty single-incidence cases in dimensions $1,2,3,4$ are respectively $0,1,6,48$; these appear as the field **singleEmptyIncidence** in the receipt.


## Completion from one facet with no empty square

An empty-free coordinate facet supplies an explicit completion. If a no-two square-free graph has such a facet, then it has a fully frustrated signed completion containing every retained edge. In particular it satisfies
$$
 u^\mathsf{T}A_Hu\le\sqrt n\,\|u\|_2^2
 \qquad(u\ge0).
$$

Order the vertices with the chosen facet first and write
$$
 A_H=\begin{pmatrix}C&D\\D&E\end{pmatrix},
$$
where $D$ is the diagonal matrix of the rung signs. Every square of $C$ is odd, so $C^2=(n-1)I$. The mixed face condition gives
$$
 E\le-DCD
$$
entrywise. If both rungs are positive, the two horizontal signs are opposite. If one rung is positive and the other negative, the horizontal signs agree. If both rungs are negative, the horizontal edges cannot both be retained, which gives the indicated inequality. Entries outside the host edges are zero on both sides.

Define the explicit completion
$$
 M=\begin{pmatrix}C&D\\D&-DCD\end{pmatrix}.
$$
It agrees with the original chosen facet and all rungs, dominates $A_H$ entrywise, and has a negative sign product on every square. Moreover $D^2=I$ and direct block multiplication gives $M^2=nI$. Entrywise domination is valid in the quadratic form for $u\ge0$, and the spectral bound for $M$ proves the displayed inequality. The argument includes $n=1$, where the facet has one vertex.

The ratio of the completed signing to the standard Clifford signing has product one around every square. Products of these ratios along paths from a fixed vertex are well-defined, since consecutive coordinate flips commute across a square and repeated flips cancel. These path products give a vertex switching between the two signings, so the retained graph is balanced. Therefore an unbalanced no-two graph must contain an empty square in each of its $2n$ coordinate facets.

If the original graph is ordinarily saturated, the completion cannot add any edge: adding one edge from a square-free supergraph would still be square-free. Hence every ordinarily saturated no-two graph with such a facet is already fully frustrated and has no empty square.

The complete Q1--Q4 replay constructs this matrix completion for one qualifying facet of every eligible graph. It checks every completed edge, entrywise containment, preservation of the chosen facet and rungs, oddness of every completed square, and the saturation conclusion. The added **facetCompletion** receipt fields count eligible graphs, strict completions and the maximum number of added edges.

## A square-free cone counterexample with two-edge faces

The three-dimensional mask $\mathtt{666}$ retains the six-cycle on vertices $1,2,3,4,5,6$. Its six faces each have two retained edges. For $u$ equal to one on these six vertices and zero on $0,7$,
$$
 u^\mathsf{T}A_Hu=12,\qquad \|u\|_2^2=6,\qquad
 \frac{u^\mathsf{T}A_Hu}{\|u\|_2^2}=2>\sqrt3.
$$
This is an explicit failure of the cone inequality in the unrestricted square-free class.

## Reproduction

Run `node no_two_spectral_checks.js` and compare stdout byte-for-byte with `no_two_spectral_checks.json`. The source contains the complete enumeration, potential check, signed-cycle search and finite constraint solver. These are executable finite certificates. Pinned Lean verification is a separate task.

## Equivalent cone formulation

Writing the signed adjacency in parity blocks as $A_H=\begin{pmatrix}0&K\\K^\mathsf{T}&0\end{pmatrix}$, the conjecture is equivalent to
$$
 \|(Kb)_+\|_2^2\le n\|b\|_2^2\qquad(b\ge0).
$$
Indeed, maximize $a^\mathsf{T}Kb$ over $a\ge0$ with $\|a\|_2\le1$, then balance the norms of the two shores. In this square class $K^\mathsf{T}K=nI+2B$, where $B$ joins the odd diagonal pairs of empty squares. Consequently the same conjecture is equivalent to
$$
 \|(Kb)_-\|_2^2\ge2b^\mathsf{T}Bb\qquad(b\ge0).
$$
The identity alone does not establish that inequality. It isolates the required comparison between empty-diagonal correlations and the negative part of the row sums.

## A quantitative minimum-degree obstruction from empty-square energy

This result applies to every graph in the no-two class, without a saturation or connectivity assumption. Here $B$ denotes the **full** empty-diagonal graph on all $2^n$ vertices, including both parity classes. Write
$$
 A^2=nI+2B,\qquad t=A\mathbf1=2d-n,\qquad b=B\mathbf1.
$$
Thus $b(x)$ is the number of empty squares containing $x$. Assume an empty square exists, and put
$$
 a=-\min_{x:\,b(x)>0}t(x),\qquad M=\max(a,3a-8).
$$
The four-corner degree bound gives $\sum_{x\in F}t(x)\le-8$ for every empty face $F$. In particular $a\ge2$. At any vertex incident with an empty face, the other three corner values are at least $-a$, because they too lie on that empty face, so
$$
 -a\le t(x)\le3a-8.
$$
Every neighbor in $B$ is such a vertex. Therefore $|(Bt)(x)|\le M b(x)$.

Because $B=(A^2-nI)/2$, the matrices commute, and
$$
 Ab=AB\mathbf1=BA\mathbf1=Bt.
$$
Consequently
$$
 M^2\|b\|_2^2
 \ \ge\ \|Bt\|_2^2
 \ =\ \|Ab\|_2^2
 \ =\ n\|b\|_2^2+2\,b^\mathsf{T}Bb.                 \tag{1}
$$
There is an integer improvement in the last term. On each edge $xy$ of the simple graph $B$, its endpoint degrees are positive integers, and
$$
 2b(x)b(y)\ge b(x)+b(y).
$$
Summing over its unordered edges gives
$$
 b^\mathsf{T}Bb\ge\sum_x b(x)^2.
$$
Equality holds precisely when every nontrivial component of $B$ is one edge. Hence (1) implies $M^2\ge n+2$, strictly if $B$ is not a matching.

The matching case is already classified by the single-incidence theorem above. All empty faces form one complete parallel family meeting every vertex, and the four remaining fibers are $K,K^c,K^c,K$ in dimension $m=n-2$, with all their squares odd. If $C$ is the signed adjacency of $K$, then $C^2=mI$. The signed degrees of the full graph are $-2+C\mathbf1$ and $-2-C\mathbf1$, so
$$
 a=2+\|C\mathbf1\|_\infty\ge2+\sqrt{n-2}.
$$
For $n\ge3$ this is strictly larger than $\sqrt{n+2}$. Combining the two cases proves the exact finite obstruction
$$
 \boxed{\quad
 \max(a,3a-8)^2>n+2,\qquad
 \min_{x:\,b(x)>0}d(x)<
 \frac{n-\min\{\sqrt{n+2},(\sqrt{n+2}+8)/3\}}2
 \quad}                                                    \tag{2}
$$
for every no-two graph with an empty face in dimension $n\ge3$. The empty graph on $Q_2$ attains equality with $a=M=2$ and $M^2=n+2$.

There is also a geometric check of the simpler implication $\min_{b>0}d<(n-2)/2$. If the opposite inequality held, every empty square would meet exactly two retained rungs in each transverse direction. An adjacent rung pair forces the translated face to contain just the edge joining the selected corners. The opposite side face is then empty and has four absent rungs in the remaining original direction, contradicting its own equality budget. Hence every rung pair is diagonal and the parallel translated face is empty. Propagation gives the complete parallel family and the four fibers $K,K^c,K^c,K$. The minimum-degree hypothesis makes $K$ exactly half-regular, whereas $C^2=(n-2)I$ and $C\mathbf1=0$ are incompatible for $n\ge3$. This argument independently checks the equality case used to rule out empty faces in $Q_6$ with minimum degree two and in $Q_8$ with minimum degree three.

### Consequence for a targeted cone test

For $c=\sqrt n$, any $u\ge0$ with $v=(A+cI)u\ge0$ satisfies the exact identity
$$
 v^\mathsf{T}(A-cI)v=2u^\mathsf{T}Bv.
$$
Thus $u^\mathsf{T}Bv>0$ would give an explicit counterexample to the cone bound, without numerical eigenvalue inference. This criterion is sufficient; no converse is asserted.

For the particular choice $u=\mathbf1$, feasibility implies $a\le\sqrt n$. If $n\le24$, integrality gives $a\le4$, so $M=a$ and $M^2\le n$, contradicting (1). The same reasoning applies to every even $n\le34$, because $a\equiv n\pmod2$ and the largest even integer below $\sqrt n$ is still at most four. These exclusions concern this uniform-vector test only; they do not settle the general cone conjecture.

### Spectral refinement and empty-face density

The same localized transport bound also yields
$$
 M^2\ge n+2\rho(B),
$$
where $\rho(B)$ is the spectral radius of the full empty-diagonal graph. Put $u_k=(I+B)^k b$. Positivity and commutation give
$$
 |Au_k|=|(I+B)^kBt|\le M(I+B)^k b=M u_k
$$
coordinatewise. Since $B\ne0$, its top eigenvalue $\rho>0$ has a nonnegative eigenvector whose inner product with $b$ is positive. Thus $(1+\rho)^{-k}u_k$ converges to a nonzero vector $w$ in its top eigenspace. All other eigenvalue ratios have modulus less than one. Adding $I$ also handles bipartite components. Passing to the limit gives $\|Aw\|_2^2\le M^2\|w\|_2^2$, whereas $A^2=nI+2B$ gives $\|Aw\|_2^2=(n+2\rho)\|w\|_2^2$.

Let $v$ be the fraction of geometric squares that are empty. The Rayleigh quotient of the all-one vector gives $\rho(B)\ge\sum_x b(x)/2^n=\binom n2 v$. Therefore
$$
 \boxed{\ M^2\ge n+n(n-1)v\ }.
$$
The replay checks its integer form $M^2 2^n\ge n2^n+8E_0$ on every existing catalogue graph with an empty face. This necessary condition applies throughout the no-two class.

### Coverage of ordinarily saturated graphs through dimension seven

In an ordinarily saturated cube graph, every missing edge belongs to a square whose other three edges are retained. In the no-two class, every vertex incident with an empty square must consequently have degree at least two. Degree zero cannot begin such a detour. If that vertex has only one retained direction $i$, both missing sides $j,k$ of its empty square must have their detours through $i$. This supplies retained $i$-rungs at the vertex, its $j$-translate and its $k$-translate, contradicting the two-rung bound over an empty square.

Suppose now that an ordinarily saturated no-two graph has an empty square. The localized parameter therefore satisfies
$$
 2\le a\le n-4.
$$
This is already impossible for $n\le5$. It gives $M\le2$ for $n=6$ and $M\le3$ for $n=7$. Both contradict the strict bound $M^2>n+2$. Hence every ordinarily saturated no-two graph in dimension at most seven has one or three retained edges in every square.

This proof resolves the dimension-seven existence question independently of computation. The historical bounded Q7 constraint-solver field remains **UNKNOWN**, since that capped run did not exhaust its search. No claim about ordinary saturation in higher dimensions follows from this argument.

### Exact finite replay of the identities

The added **signedDegreeAudit** fields cover all 89,287 graphs in the existing complete $Q_1$--$Q_4$ catalogues. For every graph, the replay multiplies the signed adjacency matrix directly, independently constructs the empty-diagonal graph, and checks $A^2=nI+2B$, $Ab=Bt$, the four-corner bound, the exact energy identity, and $b^\mathsf{T}Bb\ge\|b\|_2^2$ with its matching equality condition. For every graph with an empty face, it uses the minimum signed degree on the empty-incident vertices and checks (2) by the squared integer inequality, treating $Q_2$ separately. It also verifies the density inequality directly.

The added **emptyRungEquality** field exhausts all 256 assignments of four rung bits and four translated perimeter bits above an empty base. Exactly 27 satisfy all five permitted-face conditions. Among the six assignments with two rungs, the four adjacent patterns each force a single translated edge, and the two diagonal patterns each force an empty translated face. The **emptyLowDegreeVertices** entries additionally record 4, 440 and 631,952 checked vertices in dimensions two, three and four respectively. At each checked vertex of degree at most one on an empty face, the replay exhibits an incident missing edge with no three-edge detour. All earlier receipt fields remain unchanged. Pinned Lean verification remains pending.


## Connected graphs through dimension five

Every spanning connected no-two graph in dimension at most five has one or three retained edges in each square. Dimensions at most three can be checked in the complete catalogue. The added search proves the assertion in dimensions four and five by exhaustive contradiction with a prescribed empty face.

A cube translation and coordinate permutation can take any empty face to the first coordinate square in the encoder. These isometries preserve connectivity and every square's edge count. The search fixes that square's four edge bits to zero and leaves every other bit unknown.

Each node propagates the permitted square totals. It also computes components twice, first using all present or unknown edges and then using only present edges. A disconnected possible-edge graph rejects the node. If a present-edge component has exactly one unknown boundary edge, connectivity forces that edge present. Components are recomputed immediately after this assignment. A component with no possible boundary edge rejects the node. Every such rejection or forced bit is valid for every connected completion.

The remaining unknown edge is branched on both values, in a deterministic order. A completed assignment would be checked again for spanning connectivity, all permitted square totals and the prescribed empty face. The frontier was exhausted in both dimensions.

| Dimension | Nodes | Node cap | Outcome |
| --- | --- | --- | --- |
| 4 | 95 | 100,000 | UNSAT |
| 5 | 52,159 | 100,000 | UNSAT |

Two independently implemented control flows, recursive depth-first search and an explicit saved frontier, returned the same five-dimensional node count and complete exhaustion. A further check uses the localized degree theorem to normalize a leaf on an empty face. It exhausted 9 nodes in dimension four and 7,099 in dimension five. The published replay uses the full prescribed-empty search without this additional reduction.

The **connectedEmpty** receipt field records these completed searches. The complete updated source was rerun and matched the entire JSON receipt byte-for-byte. The result is an executable finite certificate. Pinned Lean verification remains pending.


## At most two incident empty squares

Assume every vertex belongs to at most two empty squares. Then all empty squares share one coordinate direction. Both facets perpendicular to that direction are empty-free, so the earlier facet-completion theorem gives a fully frustrated signed adjacency dominating $A_H$. Consequently
$$
u^\mathsf{T}A_Hu\le\sqrt n\,\|u\|_2^2\qquad(u\ge0),
$$
and the retained graph is balanced relative to the fully frustrated signing. The case with no empty squares follows directly from $A_H^2=nI$.

The argument uses two finite exclusions supplied by **no_two_disjoint_incidence.js**. They impose the permitted square totals and the bound of two empty faces at each vertex.

| Dimension | Prescribed empty faces | Exhausted nodes | Cap | Outcome |
| --- | --- | --- | --- | --- |
| 4 | Axes 0,1 and axes 2,3, both rooted at 0 | 97 | 20,000 | UNSAT |
| 5 | Axes 0,1 rooted at 0 and axes 2,3 rooted at 16 | 16,661 | 20,000 | UNSAT |

The solver maintains a partial assignment of the cube's edge bits. Each face must be completable to total 0, 1 or 3. When a vertex already belongs to two fully empty faces, every other incident face must be nonempty. These necessary conditions force a face's unknown bits only when all admissible completions give each such bit the same value. Counts taken at the start of a propagation pass remain sound as later assignments restrict the available completions. Every remaining unknown bit is branched on both values. A cap produces UNKNOWN, and a complete candidate is checked independently against the original conditions. Both finite runs exhausted their search below the cap.

### Three-dimensional propagation

A three-cube contains an even number of empty faces. Each retained edge contributes twice to the sum of its six face totals, and every nonempty face has odd total.

Six empty faces violate the incidence bound. Four empty faces would give 16 incidences across eight vertices, forcing exactly two at every vertex. The remaining two faces would be opposite. Every cube edge would then belong to one of the four empty faces, forcing all six faces empty. Thus every three-cube contains zero or two empty faces.

### Excluding disjoint direction pairs

Choose two empty faces with disjoint direction sets whose vertex sets have minimum Hamming distance $D$. Write their direction sets as $\{i,j\}$ and $\{k,l\}$. Their distance counts precisely the disagreeing fixed coordinates outside these four axes.

For each disagreeing coordinate $r$, the three-cube generated by the first face $F$ and $r$ has one other empty face. A parallel partner would reduce the distance to the second face $G$. An adjacent partner has type $\{i,r\}$ or $\{j,r\}$, still disjoint from $G$. Its distance to $G$ is $D-1$, plus the indicator that its newly fixed old coordinate disagrees with $G$. Minimality therefore forces the partner to attach to a boundary edge of $F$ whose fixed bit is opposite to the bit prescribed by $G$.

The two boundary edges with that property meet at the corner of $F$ opposite its closest corner to $G$. If $D\ge2$, two different disagreeing coordinates yield distinct empty partner faces through this corner. Together with $F$, they violate the incidence bound. Hence $D\le1$.

For $D=0$, the two empty faces lie in one four-dimensional face and normalize to the first finite input by coordinate permutations and bit flips. For $D=1$, they lie in one five-dimensional face and normalize to the second input. Restriction preserves the face condition and the incidence bound. The two finite exclusions therefore rule out disjoint direction pairs in every dimension.

### Obtaining a common direction

A pairwise-intersecting family of two-element sets either has a common element or contains the triangle $\{i,j\},\{i,k\},\{j,k\}$. In the triangle case, every member must be one of these three pairs, since every other pair would be disjoint from one of them.

Suppose these three empty-face types occur. For any external coordinate $r$, the other empty face in the three-cube through an empty $\{i,j\}$ face must be its parallel translate. An adjacent partner involving $r$ would be disjoint from one of the triangle's other types. Parallel translation therefore moves all three types into a common assignment of the external bits. Their three uniquely fixed internal bits specify a vertex shared by all three empty faces, contradicting the incidence bound.

All empty faces therefore share one axis. Every square in either perpendicular facet omits that axis and is nonempty. Applying the explicit facet completion proves the stated cone inequality.

The standalone finite source was rerun independently in 2.723 seconds, and complete stdout matched **no_two_disjoint_incidence.json** byte-for-byte. Kernel verification of these two finite inputs and the global reduction remains pending.


### Independent CNF and proof-certificate verification

The same finite inputs now have standard DIMACS encodings and RUP-only LRAT certificates in the worker's **certificates/no_two_disjoint** directory. For each face $F$, an auxiliary Boolean variable $y_F$ records that all four edge variables are false.

Seven clauses exclude the six two-edge patterns and the full face. Four clauses $\neg y_F\lor\neg e$ and one clause $y_F\lor e_1\lor e_2\lor e_3\lor e_4$ enforce the empty-face equivalence. At each vertex, a negative clause for every triple of distinct incident face flags enforces the incidence bound. Two positive unit flags prescribe the normalized empty faces. Thus any geometric counterexample has a satisfying extension obtained by computing its empty-face flags.

| Dimension | Variables | Initial clauses | Verified proof additions | Final empty-clause ID |
| --- | --- | --- | --- | --- |
| 4 | 56 | 610 | 70 | 680 |
| 5 | 160 | 4,802 | 5,231 | 10,033 |

The independent checker reconstructs every edge slot by deleting its coordinate bit, regenerates all clauses in their recorded order, and compares the complete formula. For each learned clause, it assumes its negation and checks every listed hint as a unit or conflicting clause. It rejects unavailable hints, satisfied hints, non-unit hints, malformed clauses and steps without a final conflict. Every accepted addition therefore follows from the current clause database. The final empty clause establishes unsatisfiability. Two deliberately corrupted proof inputs were also rejected.

The independent pass checked 610 hints in Q4 and 48,873 in Q5. The larger trimmed certificate occupies 452,298 bytes. The generator additionally checked the encoding against every Boolean edge assignment in Q2 and Q3, regenerated both proof traces and checked the raw and trimmed proofs.

From the certificate directory, run the generator with an output directory and check each written pair.

~~~sh
node no_two_disjoint_rup.js OUTPUT_DIR
node no_two_disjoint_rup_check.js 4 OUTPUT_DIR/no_two_disjoint_q4.cnf OUTPUT_DIR/no_two_disjoint_q4.lrat
node no_two_disjoint_rup_check.js 5 OUTPUT_DIR/no_two_disjoint_q5.cnf OUTPUT_DIR/no_two_disjoint_q5.lrat
~~~

The certificate audit and source hashes are preserved in **receipts/20261206T0123Z-common-axis-rup.json**. The finite semantic bridge and exact kernel-certificate sources are staged at `b39de8b01a95e4c3718fa23bca14cbaafc792097`. Pinned checker run 47593689322 is queued.


### Saturation and the scope of the incidence assumption

If an ordinarily saturated graph in the 0/1/3 class has at most two incident empty squares at each vertex, the common-axis theorem gives an empty-free facet. Its fully frustrated completion is square-free and contains the graph. Saturation forces equality with that completion. Thus every ordinarily saturated example with an empty square must have a vertex on at least three empty squares.

The common-axis statement is sharp in its incidence parameter. The six-edge four-cube mask `c3000081` has maximum empty incidence three. Its empty direction pairs include both `0,3` and `1,2`. Its 24 faces have counts 10, 12, 0, 2, 0 at edge totals zero through four. It still has a switching potential.

Switching balance itself can fail at maximum empty incidence four. Five-cube mask `8b03401301c128008d92` has 23 edges and face counts 16, 50, 0, 14, 0. All ten direction pairs have an empty face. Its retained cycle
`0,8,9,25,27,11,15,31,30,22,23,21,20,16,0`
has Clifford sign minus one. The two examples are checked in the `incidenceScope` field of **no_two_spectral_checks.json**. Whether incidence three always guarantees switching balance remains open here, as does the general positive-cone inequality.

The companion **saturated_empty_links.md** proves that every empty-incident vertex has at least nine incident empty faces and that ordinary saturation forces coverage through dimension nine. Its local detour and spectral argument is analytic. The independent **q8_saturated_no_two.md** gives an alternative proof through dimension eight by a degree-moment equality, product decomposition and finite four-cube factor classifications. Those statements retain both the ordinary saturation and the 0/1/3 assumptions. The earlier time-limited Q8 search keeps its recorded UNKNOWN outcome.
