# Four center coordinates control the family of mixed incidence curves

Fix the nonlinear components $X,Y$ of degree at most three appearing in [CUBIC-CORRESPONDENCES.md](CUBIC-CORRESPONDENCES.md). This argument applies to distinct components and to a residual self-cubic. It strengthens the weighted estimate in [CUBIC-EXPONENT.md](CUBIC-EXPONENT.md). All constants below are uniform in the component equations and in the generic real affine linear projection used for the finite set of endpoint points and curves.

## An algebraic coefficient family of dimension at most four

Fix that projection $L$ from pairs of plane endpoints to an affine plane. Over the complex numbers, a pair of distinct finite centers $v,w$ has four affine coordinates. Let $E_{vw}$ be the set of projected endpoints $L(x,z)$ obtained from proper chains with $x,z\in X$, $y\in Y$, with $x,y,v$ and $y,z,w$ collinear. Require the endpoints and intermediate point to be smooth, the successive entries on each chord to be distinct, and the two chord lines to be distinct. These conditions are polynomial equalities and inequations, with existential quantification over $x,y,z$. The description uses only bounded degrees and bounded numbers of variables. At a good center pair, this is a generically dense subset of the irreducible projected endpoint curve established in the correspondence argument. All such chains belong to that curve, and the deleted singular, coincidence and collinear-center conditions remove only a proper closed subset of its generic construction. The finite incidences coming from coinciding chord lines remain counted by the earlier incidence argument.

Set $D=108$. In the projective coefficient space of plane polynomials of degree at most $D$, impose the following conditions on $(v,w,[F])$ over the complex numbers.

1. The polynomial $F$ is nonconstant and irreducible. This condition is constructible by excluding products of two nonconstant polynomials of degrees summing to at most $D$, on finitely many affine coefficient charts.
2. Every point of $E_{vw}$ belongs to $Z(F)$.
3. There are $D^2+1$ distinct points of $E_{vw}$. This is a first-order condition with a fixed number of point variables.

At a good center pair the irreducible polynomial defining the projected curve satisfies all three conditions. At **any** center pair there is at most one qualifying coefficient point. Indeed, two different irreducible polynomials of degree at most $D$, up to scalar, have at most $D^2$ common points by Bézout. This proves the fiber bound even at special center pairs where the chain relation changes dimension or is reducible.

The resulting graph is constructible by quantifier elimination for algebraically closed fields. The fiber dimension theorem on each locally closed stratum shows that its dimension is at most four, from the finite fibers over $(v,w)$. Its projection to coefficient space has Zariski closure $Z$ of dimension at most four. This closure is defined over the reals because all the component and projection coefficients are real and the construction commutes with complex conjugation.

There is a single bound on the degree and number of components of $Z$. To see uniformity, include the component coefficients and projection matrix as *free variables* in the formula and eliminate all the quantified variables once, including the four center coordinates for the coefficient projection. The resulting Boolean combination has a fixed finite number of polynomials of fixed bounded degrees. Specializing the free geometric parameters preserves these bounds, including when some specialized polynomials vanish identically. A locally closed clause is the intersection of an algebraic set with open polynomial nonvanishing conditions. Its closure is a union of those components of the algebraic set meeting that open set. Bézout bounds the sum of their degrees in terms of the defining degrees, number of equations and ambient dimension. Finitely many clauses and finitely many projective charts give a uniform bound for the projective closure. The quantifier elimination and constructibility statements used here are Theorem 1.23 and Corollary 1.24 of [Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*, Chapter 1](https://www.cs.umd.edu/~gasarch/COURSES/752/S25/slides/AlgorithmsInRealAlgGeom.pdf).

Sharir–Zahl's coefficient-family definition allows a possibly reducible algebraic variety. Adjoining a fixed real projective four-plane to $Z$ gives a family of dimension exactly four with uniformly bounded complexity. Only the actual projected curves enter the incidence estimate, and their complex closures are pairwise distinct and irreducible. Thus the no-common-component hypothesis holds. Different ordered component pairs may use different projections and different parameter varieties. The uniform complexity bound allows their incidence estimates to be summed. See Definition 3.1, the precise form of Theorem 1.3 in §3.2, and Appendix B of [Sharir and Zahl, *Cutting Algebraic Curves into Pseudo-segments and Applications*](https://arxiv.org/pdf/1604.07877).

## The weighted saving

Keep the disjoint sets of sizes $m_i$ and the at most $n$ external centers from the weighted estimate. With $s=4$, Sharir–Zahl's main exponents are $a=1/2$ and $b=7/8$. Given any fixed $e>0$, the preceding weighted summation yields
$$
 O_e\bigl(n^{15/8+e}k+n^{11/6}k^{5/6}
       +n^{3/2}k^{3/2}+nk^2\bigr)
$$
for the sum of mixed triples over all ordered distinct components and the residual self-cubics.

For a self-conic with $m_i$ assigned points, use the three-degrees-of-freedom Pach–Sharir estimate on at most $m_i^2$ endpoint pairs and at most $n^2$ distinct Möbius graphs. The diagonal center pairs contribute at most $m_i n$ chains. Every nonidentity Möbius graph represents at most four ordered center pairs, by the trace equation and the at-most-four-collinear property of the centers. The graph family has at most two intersections per distinct pair and three suitably incident points determine a graph uniquely. Thus Cauchy–Schwarz bounds this self-conic's triple count by
$$
 O\bigl(m_i^{11/10}n^{4/5}+m_i^{3/2}+m_i^{1/2}n\bigr).
$$
Here $m_i\sqrt n$ from the diagonal is absorbed since $m_i\le n$. Summing gives $O(n^{19/10}+n^{3/2}k^{1/2})$, by $\sum m_i^p\le n^p$ for $p\ge1$ and $\sum\sqrt{m_i}\le\sqrt{kn}$. See [CONIC-SECANTS.md](../CONIC-SECANTS.md) for the chord and trace identities.

Fix $0<h<1/8$. At $k=O(n^{1/8-h})$, choose $e=h/2$. The leading term becomes $O_h(n^{2-h/2})$, and every secondary term above is $o(n^2)$. The wholly covered lines are also $o(n^2)$ since $1/8<2/9$, as established in [REAL-CURVES.md](../REAL-CURVES.md). Removing every cubic with at least $n^{7/8+h}$ remaining points uses at most this many components up to an absolute factor. The residual-triple injection in [CUBIC-EXPONENT.md](CUBIC-EXPONENT.md) then gives at least $(\delta-o_h(1))n^2$ proper collinear triples, assuming the original $n$-point five-free configuration had at least $\delta n^2$ four-point lines. Writing $r$ for the residual size, the pair bound gives $r\gg_\delta n$, so every real cubic meets it in $O_{\delta,h}(r^{7/8+h})$ points. The loss $h>0$ comes from the incidence theorem. The exact endpoint exponent $7/8$ remains outside this argument.
