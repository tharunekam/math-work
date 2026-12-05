# Exact maximum when each directional row is a subcube

Suppose the set of sites retaining edges in each direction of \(Q_n\) is either empty or a subcube of its \((n-1)\)-dimensional site cube. Thus each nonempty row is specified by a single conjunction of prescribed bits. Under this restriction the exact maximum average degree of a square-free graph in every positive dimension is
\[
             h+\frac{r}{2^h},\qquad n+1=2^h+r,\quad 0\le r<2^h .
\]
Multiply by \(2^{n-1}\) for the edge count. The extremal edge density is the displayed expression divided by \(n\). The following proof gives a stronger moment inequality for every such graph.

## Upper bound by counting reachable vertices

Let \(A(x)\) be the set of retained directions incident to \(x\), and \(D(x)=|A(x)|\). From \(x\), count all \(2^{D(x)}\) destinations \(y=x\mathbin{\triangle} B\) with \(B\subseteq A(x)\). A destination need only differ from the source on originally active directions. Travelling along a path is unnecessary.

For fixed \(y\), consider the family of these difference sets \(B\). It shatters no pair of directions \(i,j\). Indeed, if no possible source has both active, then no such \(B\) contains both. Otherwise take a source with both active. If both rows leave the other coordinate free, the opposite \(i\)- and \(j\)-edges are also present, contradicting square-freeness. Therefore row \(i\) requires bit \(j\) to have some fixed value, or conversely. In the first case, whenever \(i\in B\), the source \(x=y\triangle B\) satisfies that requirement. The value of \(\mathbf1_{j\in B}\) is determined by the prescribed bit and \(y_j\). Thus the two traces containing \(i\) cannot both occur. The other case is symmetric. The Sauer–Shelah lemma now bounds the number of possible \(B\)'s by \(1+n\), since the only possibly shattered sets are the empty set and singletons.

Summing over destinations proves
\[
                   \sum_x 2^{D(x)}\le 2^n(n+1).
\]
For integer \(d\ge0\), \(2^d\ge 2^h(1+d-h)\). When \(d<h\) the right side is nonpositive; for \(d=h+k\) this is \(2^k\ge1+k\). Averaging gives the claimed maximum as an upper bound. The same estimate applies to any block of directions by fixing all coordinates outside it.

## A construction attaining the bound for every dimension

Take the first \(n\) nodes of a binary tree in breadth-first order. Each node labels one direction. Its row requires exactly the ancestor bits that lead from the root to that node, with zero for a left branch and one for a right branch. The node's own bit is free. Incomparable nodes require opposite bits at their last common ancestor, so their rows cannot be simultaneously active. For comparable nodes, toggling the ancestor bit switches off the descendant row whenever that row was active. Hence a full square is impossible.

Every assignment activates one path. There are \(h\) complete levels of internal nodes. The \(r\) nodes on the next level each lie on the random path with probability \(2^{-h}\). This gives mean degree \(h+r2^{-h}\), attaining the upper bound. In particular, for \(n=2^h-1\) the constructed graph is exactly \(h\)-regular. Every row is also an affine halfspace since a conjunction tests whether all prescribed literals hold.

The direct enumeration in *threshold_tree.py* verifies the directional masks, invariance under toggling their own coordinate, every square, the exact edge count, and regularity in the complete-tree cases through \(Q_{15}\). Run `python3 -B threshold_tree.py` and compare with *threshold_tree.txt*. The finite replay and the all-dimensions written proof are separate evidence. The corresponding Lean proof is being checked on the pinned verification branch.
