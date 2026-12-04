# Two-facet phase splicing and transverse transport of degree discrepancy

Let H be a globally edge-maximal-by-count square-free graph in Q_n,
with n>=2. Split along coordinate i into square-free facets H0,H1 on
the M=2^(n-1) base sites. Write S for the retained vertical sites,
`t_i=|S|-M/2`, `J=H0 union H1`, `L=H0 intersection H1`, and
`r(x)=d_H0(x)-d_H1(x)`. This is a global edge-count comparison; it
needs no degree-energy minimization. It does not exclude dense regular
graphs or prove a bound on the original limiting density.

## 1. Splice two phases into a single square-free facet

Choose an arbitrary partition of sites into A and B, and let f=+1 on
A, -1 on B. Retain every H0 edge internal to A and every H1 edge
internal to B. Among the crossing edges, permit only those common to
both original facets, and select some of those to form a graph K.

The only potential new full square has two adjacent A sites and two
adjacent B sites. A monochromatic phase square is contained in its
original facet. On a 1+3 phase square, a full K square would already
be full in the majority facet, since both crossing edges are common.
On an alternating 2+2 square all four edges would be common, also
impossible. For the remaining adjacent 2+2 pattern, the two crossing
edges are parallel. A full square occurs exactly when both are chosen
and both internal edges belong to their prescribed facets.

Consequently build, for each transverse coordinate j, a conflict graph
C_j on the common crossing j-edges: join a pair exactly when they are
the parallel crossing sides of one of those potentially full squares.
The graph C_j is a subgraph of a cube of dimension n-2, hence bipartite
(the n=2 case has no base squares). The splice K is square-free exactly
when the crossing sites selected in each C_j are independent. Taking a
maximum independent set separately for each j yields a legal K and
retains `alpha(C_j)>=|V(C_j)|/2` common crossings in that direction.
A simpler sufficient selection is the larger of two universal
checkerboard choices; neither can contain parallel sides of a face.

## 2. The global phase-cut inequality

Clone K into both i-facets and retain any maximum independent set of K
as the new vertical sites. The resulting Q_n graph is square-free and
has `2 e(K)+alpha(K)` edges. Since K is a cube subgraph, `alpha(K)>=M/2`.
Global extremality of H therefore gives the following exact comparison:

\[
t_i\ge\frac12\sum_x r(x)f(x)-|\partial_J A|
  +\sum_j\bigl(2\alpha(C_j)-|V(C_j)|\bigr)
  +\alpha(K)-M/2.
\tag{1}
\]

To check the arithmetic, the internal splice contributes

\[
2e_{H0}(A)+2e_{H1}(B)
=e(H0)+e(H1)+\tfrac12\sum_xr(x)f(x)
 -|\partial_J A|-|\partial_L A|.
\]

The last two terms count the cut with multiplicity across the two
facets. The selected common crossings contribute `2 sum_j alpha(C_j)`
to twice the edge count, and `sum_j |V(C_j)|=|partial_L A|`.
This proves (1). Dropping both nonnegative bonuses and allowing the
opposite phase assignment yields

\[
\boxed{\quad
\tfrac12\left|\sum_x r(x)f(x)\right|
\le t_i+|\partial_J A|.
\quad}
\tag{2}
\]

For a constant phase this recovers the earlier facet-cloning inequality
`t_i>=|e(H0)-e(H1)|`. For arbitrary phases it also detects local
discrepancies separated by a small cut in the transverse **union**.
By threshold integration, for `u:sites->[-1,1]`,

\[
\left|\sum_x r(x)u(x)\right|
\le2t_i+\sum_{xy\in J}|u(x)-u(y)|.
\tag{3}
\]

## 3. Equivalent integral transport consequence

Give each undirected J edge unit transport capacity. Add a source with
capacity `r(x)_+` into site x and a sink arc of capacity `(-r(x))_+`
from x. The cut with source-side sites A has capacity

\[
c(A)=\sum_{x\notin A}r(x)_+
 +\sum_{x\in A}(-r(x))_+ +|\partial_J A|.
\]

The objective in (2) before taking absolute value is
`(1/2)sum|r|-c(A)`. Thus all phase inequalities imply a minimum cut,
and hence an integral maximum flow, of value at least
`(1/2)sum|r|-t_i`. Opposing flows on an undirected edge can be canceled,
so the final net capacity is at most one. Routing one unit removes two
units of absolute source/sink discrepancy. Equivalently there exists
an integral transverse edge flow F with `|F_e|<=1` such that

\[
\boxed{\qquad
\sum_x|r(x)-\operatorname{div}F(x)|\le2t_i.
\qquad}
\tag{4}
\]

For example, summing over connected components of J gives
`sum_K |e_H0(K)-e_H1(K)|<=t_i`, because no flow crosses components.
Summing the residual budgets over directions gives
`sum_i 2t_i=2(e(H)-n*2^(n-2))`. This is an upper bound on the part of
each facet-degree discrepancy that cannot be routed transversely.
It is not an upper bound on the surplus t_i itself.

## Relation to other global exchange arguments

The arbitrary-vertex-set trial in
`../overlap/global-extremizer-cut-fourier-bound.md` compares a graph
with a random automorphic copy inside a cut and controls the centered
**degree function** by a weighted ambient boundary. The operation
here uses two specific opposite facets and controls their **degree
difference** by the transverse union cut plus a directional surplus.
It changes transverse multiplicities and vertical sites. It is also
different from singleton-edge recoloring between fixed facets, which
preserves both those quantities and uses degree-energy minimality.
No implication that (4) alone controls the mean surplus, middle-band
Fourier mass, or total forced pressure has been established.
