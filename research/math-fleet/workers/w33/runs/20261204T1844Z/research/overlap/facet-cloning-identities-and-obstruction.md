# Facet cloning: exact optimization, necessary inequalities, and a global obstruction

These statements concern square-free spanning subgraphs of a cube. They
are ordinary mathematical results with an independently checked finite
example, not Lean certificates or a proof of the Erdős 86 limit.

## 1. Exact two-facet optimization

Write `Q_n=Q_(n-1) x {0,1}`, with `n>=2`, and let `K=2^(n-1)`.
Let the horizontal facet graphs be `H_0,H_1`, and identify a set `V` of
their common vertex labels with the retained vertical edges. Put
`J=H_0 intersect H_1`.

The resulting cube graph is square-free if and only if both horizontal
graphs are square-free and `V` is independent in `J`. Indeed, a mixed
coordinate square is full exactly when its horizontal edge belongs to
both facets and both its endpoint labels belong to `V`.

Consequently, writing `M_n=ex(Q_n,C_4)` and `alpha` for independence
number, the exact identity is

\[
M_n=\max_{H_0,H_1}
 \bigl(e(H_0)+e(H_1)+\alpha(H_0\cap H_1)\bigr),
\tag{1}
\]

where each facet graph ranges over square-free subgraphs of `Q_(n-1)`.
Literal cloning of one facet gives only

\[
2e(H_b)+\alpha(H_b).
\tag{2}
\]

For fixed facets, the degree energy of a choice `V` is exactly

\[
E(G)=E(H_0)+E(H_1)
 +2\sum_{x\in V}(d_{H_0}(x)+d_{H_1}(x))+2|V|.
\tag{3}
\]

Thus a global maximum-edge, minimum-energy graph must use a maximum
independent set of the intersection, of minimum weight
`sum_(x in V)(d_0(x)+d_1(x))` among such sets. This weighted condition
does not compare against a cloned graph that has fewer edges.

## 2. Every direction of a global maximizer contains at least half its edges

Suppose `G` has exactly `M_n` edges. Let `e_b=e(H_b)` and `v=|V|`.
Each facet graph is bipartite on two classes of size `K/2`, so it has an
independent set of size at least `K/2`. Cloning the denser facet and using
such a vertical set gives

\[
e_0+e_1+v\ge 2\max(e_0,e_1)+K/2.
\]

Therefore the sharp comparison supplied by this construction is

\[
\boxed{\quad v\ge K/2+|e_0-e_1|.\quad}
\tag{4}
\]

In particular, every coordinate direction in every global edge maximizer
has at least half its available edges, and `|e_0-e_1|<=K/2`.
No degree-energy minimality is needed for (4).

For the uniform measure on cube vertices let `d(x)` be degree, let
`p_i` be the retained proportion in direction i, and use the Fourier
character `chi_S(x)=(-1)^(sum_(i in S)x_i)`. Direct edge counting gives

\[
\widehat d(\{i\})=\frac{e_0-e_1}{K},
\qquad
|\widehat d(\{i\})|\le p_i-\frac12\le\frac12.
\tag{5}
\]

Thus the total contribution of first-order Fourier coefficients to degree
variance is at most `n/4`. More precisely, with
`h=E[d]-n/2=sum_i(p_i-1/2)`,

\[
\sum_i |\widehat d(\{i\})|\le h,
\qquad
\sum_i\widehat d(\{i\})^2\le h/2\le n/4.
\tag{6}
\]

These are constraints on first-order degree variation, not a bound on
the full variance.

## 3. Hall deficiency is precisely the vertical surplus

Let `L,R` be the two parity classes of `Q_(n-1)`, each of size `K/2`.
For every bipartite graph J on these classes,

\[
\alpha(J)=\frac K2+
 \max_{A\subseteq L}\bigl(|A|-|N_J(A)|\bigr).
\tag{7}
\]

This needs no matching theorem: for fixed `A`, the largest independent
set whose intersection with L is A is `A union (R minus N_J(A))`.
Taking the maximum proves (7).

Since a global maximizer uses `v=alpha(J)`, the excess of a direction's
vertical-edge count above `K/2` is exactly this Hall deficiency. A fixed
positive asymptotic density excess would therefore require a positive
average normalized Hall deficiency in the intersections of opposite
facets. Establishing small deficiencies from global optimality is an
additional problem; it does not follow from bipartiteness alone.

## 4. Literal cloning loses edges in a regular global optimum

Here is an exact example in `Q_4`. At vertex x, omit just the coordinate
specified by this table, indexed by x=0,...,15:

```
3, 1, 2, 1, 0, 0, 2, 3, 3, 2, 0, 0, 1, 2, 1, 3
```

Every specified omitted edge agrees at its two endpoints, so the retained
graph is 3-regular with 24 edges. Every coordinate square has exactly
three retained edges. There are 24 squares, and every cube edge lies in
three squares, so any square-free subgraph has at most
`3*24/3=24` edges. The example is therefore a global edge maximizer.

Its degree energy is `16*3^2=144`, the minimum possible at 24 edges by
`sum d^2 >= (sum d)^2/16`. Thus it already satisfies the global
maximum-edge, minimum-energy normalization.

For **every** one of the four coordinate splittings, both horizontal
facets have nine edges and independence number four. Their intersection
has independence number six, achieved by the actual six vertical edges.
Therefore

\[
9+9+6=24,
\qquad
2\cdot9+4=22.
\]

Cloning either facet, even after optimizing all vertical edges, loses
two edges. This occurs for every coordinate of the example. The finite
checker enumerates all independent sets of each eight-vertex facet and
intersection, and checks all cube faces and common-neighbor pairs.

The example excludes an exact edge-preserving literal-cloning step,
including at a regular global minimum-energy extremizer. It is finite;
it does not rule out a more elaborate symmetrization with asymptotically
negligible density loss. Relabeling one copy independently is a different
operation and is not excluded by this example.

## Status of the variance question

Equation (3) is the exact energy comparison available for fixed facets.
Equations (4)-(6) control directional imbalance and first-order degree
variation. Neither establishes `Var(d)=o(n^2)`: contributions from
higher-order Fourier coefficients remain. A separate note records
exact face-sampling bounds on those coefficients and the remaining
uncontrolled range.

No asymptotic variance theorem, density-preserving regularization, or
counterexample to the root conjecture is claimed here.
