# Missing components and upper shadows

Let \(X\) be a finite integral-acyclic simplicial complex of dimension \(n\) on \(m\) vertices. For \(2\le p\le n\), call two absent \(p\)-element faces adjacent when their union has at most \(p+1\) vertices. Write \(g=m-p\).

## The component bound

In an inclusion-maximal acyclic extension \(Y\), every absent \(p\)-face \(e\) has a second absent facet inside \(e\cup\{v\}\) for each exterior vertex \(v\). Otherwise that enlargement and \(e\) give a free pair. Each connected component \(C\) of absent \(p\)-faces inherits this condition.

Fix a \((p-1)\)-face \(r\). Of its \(g+1\) one-vertex enlargements, let \(a\) belong to \(C\) and \(b\) be outside \(C\). For a selected apex \(u\) and an unselected apex \(v\), the second-facet condition supplies a member of \(C\) whose vertices outside \(r\) are exactly \(\{u,v\}\). Distinct pairs give distinct members. Consequently \(|C|\ge a+ab\). If \(a\ge2\) and \(b\ge1\), then \(a+ab-2g=(a-2)(b-1)\ge0\). Every member of \(C\) belongs to a star with at least two selected apices. Below \(2g\) that star must be full. Two distinct full stars already have at least \(2g+1\) members in their union, so \(C\) must itself be one full star.

A full star cannot be an isolated component in a maximal acyclic extension. Write its center as \(r\) and fix \(t=r\cup\{u\}\). Every facet \(s\ne r\) of \(t\) belongs to \(Y\), since enlarging \(s\) by a vertex outside \(t\) gives a \(p\)-face adjacent to \(t\) but outside the star. If \(r\) were absent, the free pair \(r,t\) would enlarge \(Y\). If \(r\) is present, the signed boundary of \(t\) is an integral cycle in \(Y\) with a unit coordinate at \(r\). No \(p\)-face of \(Y\) contains \(r\), so the cycle cannot bound. It follows that each nonempty component of maximal \(Y\) has at least \(2g\) members.

Upon enlarging an initial \(X\), the missing faces form a subset of the original deficit. Components can split or disappear. Thus if each initial component has fewer than \(2g\) faces, some original-vertex acyclic extension contains the entire \(p\)-element layer. At \(p=n\) this gives the registered conclusion regardless of the total number of missing ridges.

## The quadratic and cubic lower-skeleton bounds

For \(p=n-1\), put \(k=m-n\) and \(g=k+1\). The complements of \(2g\) absent \(p\)-faces are \(g\)-sets. The first \(2g\) uniform sets in colex order are obtained by taking every \(g\)-face from two adjacent \((g+1)\)-vertex blocks and deleting the last \(g\)-face. Any positive shadow of this comparator still includes the full corresponding layer of both blocks: a proper subface at least two vertices below a block can be extended by deleting either of two exterior vertices. The iterated Kruskal–Katona theorem gives at least
\[
\binom{g+1}{i+1}+\binom{g}{i+1}
\]
upper cofaces \(i\) levels above the original missing family, for \(1\le i\le g\). The case \(i=1\) gives \(g^2\) absent ridges. At \(i=2\), every such coface is bad by the previously checked two-exterior-vertex obstruction in a maximal extension. Hence an initial complex has a complete-lower-skeleton acyclic extension whenever it has fewer than \((k+1)^2\) missing ridges or fewer than \(\binom{k+2}3+\binom{k+1}3\) bad cofaces.

## A 33-vertex example

Take the cone on the complete two-skeleton on 32 base vertices and split those vertices into four disjoint blocks of size eight. Remove each triangle contained in a block together with its unique incident tetrahedron. Each removal is a free-pair collapse, so the three-dimensional result is integral-acyclic. The 224 missing triangles form four components of 56 each. Since \(m-n=30\), all four satisfy the component bound. There are exactly 280 bad tetrahedral cofaces, namely the four-vertex subsets of the four blocks. A triangle belongs to at most five of these, so every ridge cover has size at least 56. This example falls outside both the 58-bad-coface cutoff and the 30-ridge cover bound.

## Verification records

The finite comparison independently enumerated 67,643 nonempty families at \((m,p)=(4,2),(5,2),(5,3),(6,2),(6,4)\). Among 14,336 stopping families the 45 below \(2g\) were full stars. Both one- and two-level shadow inequalities held for every one of the other 14,291 families. Direct enumeration of all four-subsets in the example confirmed 280 bad cofaces and maximum ridge incidence five.

Lean sources are in StoppingFamilies.lean, TwoBlockShadow.lean, StoppingShadows.lean, StoppingComponents.lean, and SharpResidual.lean. The [stopping-family kernel archive](../warm-cover-receipts/47510061835-1/r3-5e7a27bc80a32868345a3dd6887306ddbdb2c53a/checker.zip) confirms star rigidity, the maximal-complex deficit bound, and completion of a layer with fewer than twice its ambient codimension many missing faces. All seven commands succeeded. The four audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Archive SHA-256 is `d3e3dbc69385b816bd1d046cd68c51cac9f89d87eb447a239d3ce2396c185397`. The [physical shadow archive](../warm-cover-receipts/47510644910-1/r3-b1c6c30785fdd0f0bc27ac25769534c871d9ebbf/checker.zip) verifies the iterated Kruskal–Katona inequality and the precise quadratic and cubic H1 extension criterion. All 14 commands exited zero on nine modules. All eight axiom reports give the same three standard axioms. Archive SHA-256 is `d7d2b4bad7e14d19239da6f720e5144ab04d413de9d69447402b5fca87a7fb9f`. The componentwise, sharpened root and independent block-selector runs are pending. The independently verified prior [second-weight cutoff and original-root reduction](MaximalObstruction.md) supplies the top residual used by SharpResidual.
