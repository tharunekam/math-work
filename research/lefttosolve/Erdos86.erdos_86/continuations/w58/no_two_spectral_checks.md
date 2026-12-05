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

## Reproduction

Run `node no_two_spectral_checks.js` and compare stdout byte-for-byte with `no_two_spectral_checks.json`. The source contains the complete enumeration, potential check, signed-cycle search and finite constraint solver. These are executable finite certificates. Pinned Lean verification is a separate task.

## A useful equivalent cone formulation

Writing the signed adjacency in parity blocks as $A_H=\begin{pmatrix}0&K\\K^\mathsf{T}&0\end{pmatrix}$, the conjecture is equivalent to
$$
 \|(Kb)_+\|_2^2\le n\|b\|_2^2\qquad(b\ge0).
$$
Indeed, maximize $a^\mathsf{T}Kb$ over $a\ge0$ with $\|a\|_2\le1$, then balance the norms of the two shores. In this square class $K^\mathsf{T}K=nI+2B$, where $B$ joins the odd diagonal pairs of empty squares. Consequently the same conjecture is equivalent to
$$
 \|(Kb)_-\|_2^2\ge2b^\mathsf{T}Bb\qquad(b\ge0).
$$
The identity alone does not establish that inequality. It isolates the required comparison between empty-diagonal correlations and the negative part of the row sums.
