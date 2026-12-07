# Simple theories: a countable shift-graph cover

**Result (ZFC, independently reviewed written proof).** Let \(G\) be a simple undirected graph whose complete first-order theory, in the countable graph language, is *simple in the model-theoretic sense*. If \(G\) omits some fixed finite clique, its edges are a countable union of triangle-free graphs. More precisely, the layers may be taken bipartite or homomorphic to an ordinary two-coordinate shift graph. There is no cardinality or continuum-arithmetic restriction. Thus, if Erdős 595 has a witness, its complete theory is not simple.

This strengthens the [stable-theory result](StableGraphTriangleFreeCover.md) by a different argument. The earlier proof also gives a separate three-coordinate test on full infinitary ordered-tuple orbits. Neither argument proves existence or nonexistence of the original witness. The present result is a written theorem, not a Lean receipt.

## Countable hulls and the overlap

Write \(L=\{E\}\). Well-order the vertices. By local character of nonforking in a simple theory, for each vertex \(v\) the type of \(v\) over its strict predecessors does not fork over some countable subset of those predecessors. For nonminimal vertices enlarge that base if necessary to be nonempty and enumerate it with a sequence of unary functions \(F_n(v)\), repeating entries if needed. At the minimum give all \(F_n\) an arbitrary value. Expand the graph by these functions, the well-order, a fixed constant, and countably many iterated Skolem functions for the whole resulting language \(L'\). This expansion need not have simple theory; nonforking always refers to the original \(L\).

Let \(A_v=\operatorname{Sk}_{L'}(v)=\operatorname{dcl}_{L'}(v)\), and fix an enumeration \(t_0(z),t_1(z),\ldots\) of all unary \(L'\)-terms, with \(t_0(z)=z\). These terms enumerate \(A_v\). Each hull and the intersection of two hulls are closed under the Skolem functions, and the intersection contains the named constant. Their reducts are elementary submodels. By choice of the \(F_n\) and base monotonicity, each \(\gamma\) is independent from its entire predecessor set over \(A_\gamma\) intersected with that predecessor set. The singleton hulls are well-ordered under the chosen order. Therefore [HKS, Lemma 3.1] gives
\[
A_x\mathrel{\perp}_{A_x\cap A_y} A_y
\]
for every two vertices \(x,y\).

Suppose adjacent \(x<y\) have the same complete one-type in the expanded language. Term transport \(h(t_i(x))=t_i(y)\) is a well-defined elementary isomorphism \(A_x\to A_y\). It cannot fix every member of \(R=A_x\cap A_y\). Otherwise the two term enumerations have the same complete \(L\)-type over the elementary submodel \(R\); they are independent over \(R\) by the preceding lemma. The independence-theorem corollary for simple theories produces an indiscernible sequence starting with those two tuples in an elementary extension. This is exactly the use made in the last paragraph of the proof of [HKS, Proposition 3.2, p. 239], which references Tent–Ziegler, Lemma 7.4.8. The elements in the \(t_0\)-positions consequently form an infinite clique, contradicting the same first-order finite-clique prohibition in that extension. The base is a model, so equality of types here gives the needed Lascar strong type. No four-amalgamation over an arbitrary triangle is assumed.

Choose a point of \(R\) moved by \(h\). For some \(i,j\) this says exactly
\[
t_i(x)=t_j(y), \qquad t_i(y)\ne t_j(y).
\]
Also \(t_i(x)\ne t_j(x)\), by equality of expanded one-types.

## Where the countable colours come from

There are countably many parameter-free unary \(L'\)-formulas. For edges between unequal expanded one-types, colour by the first formula on which the endpoints disagree. Each layer is bipartite.

For an edge \(x<y\) in one type, colour by a witnessing \((i,j)\), tagging these colours separately. If \(x<y<z\) made a monochromatic triangle then
\[
t_i(x)=t_j(y),\qquad t_i(x)=t_j(z),\qquad t_i(y)=t_j(z).
\]
These equalities imply \(t_i(y)=t_j(y)\), contradicting the witness on \(xy\). This proves the countable triangle-free cover.

For the shift-graph refinement, split an \((i,j)\)-layer once according to whether \(t_j(v)<t_i(v)\) or the reverse; the comparison is the same at both endpoints, since their expanded one-types agree. Map each incident vertex \(v\) to the increasing rearrangement of the pair \((t_j(v),t_i(v))\). Along an edge \(x<y\), the equality \(t_i(x)=t_j(y)\) identifies the second coordinate of one increasing pair with the first of the other. This is precisely a shift edge. Another explicit description assigns \(v\) the unit vector
\((e_{t_i(v)}-e_{t_j(v)})/\sqrt2\) in the real Hilbert space on the original ordered vertex set. On each edge the two diagonal coincidences are impossible and at least one cross coincidence is forced; the inner product is at most \(-1/2\). Thus each of these layers has a vector 3-colouring as well.

## Source and scope

Y. Halevi, I. Kaplan and S. Shelah, [*Infinite cliques in simple and stable graphs*](https://msp.org/mt/2025/4-3/mt-v4-n3-p02-p.pdf), *Model Theory* 4 (2025), Lemma 3.1 and proof of Proposition 3.2, pp. 236–239. We use their local-base Skolem expansion, hull-independence lemma and indiscernible-sequence step. Their published proposition extracts a suitably aligned adjacent pair from a *vertex* chromatic bound at a specified size. Here the countable colouring of the *edges* by type differences and misaligned term slots dispenses with that size and vertex-chromatic hypothesis. This does not assert that the adjacency formula alone is unstable in every possible witness; full-theory simplicity is the hypothesis of the argument.
