# Six four-vertex facets

For \(k=m-n=4\), any six unused \(n\)-ridges covering all bad \((n+1)\)-sets suffice for integral-acyclic completion under the W112 lower-skeleton reduction. This extends the preceding \(k+1\) bound by one at \(k=4\). It holds for all \(m\) with this codimension. The finite verification is in C++ with exact integer arithmetic; it is not a Lean proof.

In the notation of [the general covering reduction](SmallUnusedCover.md), form \(B\) as the union of the six four-vertex complement facets. Its required quotient is \(G^2(B)=C^2(B;\mathbb Z)/\delta C^1(B;\mathbb Z)\). A coordinate basis for this group lifts to actual top cofaces, and the remaining sparse columns supply the other part of a physical integral basis.

## Removing dominated ground vertices

For any finite complex \(K\), write \(G^q(K)=\widetilde C^q(K)/\delta\widetilde C^{q-1}(K)\). If every facet containing a vertex \(v\) also contains \(w\ne v\), deletion of \(v\) has a simplicial retraction carrying \(v\) to \(w\) and fixing all other vertices. Thus every cocycle on \(K-v\) has a cocycle extension to \(K\). Restriction of \(G^q\) is surjective, and its kernel is the relative cochain quotient: subtract an extension of an old primitive to obtain a private representative; subtract a cocycle extension of an old restriction to see that all new relations come from relative primitives. The oriented new faces, which contain \(v\), identify this kernel with \(G^{q-1}(\operatorname{link}_K v)\), up to orientation of the join with \(v\).

The link is a cone with vertex \(w\). On a cone, the quotient has a coordinate basis consisting of faces that avoid its apex. Indeed the coboundary of each apex-free face of degree one lower contains exactly its own cone face with unit coefficient, so those relations eliminate all faces through the apex. The coboundaries of lower faces through the apex give no further relations, by \(\delta^2=0\). This includes augmented degree zero. Consequently a coordinate basis after deleting \(v\) extends to one before deletion, in the fixed degree of interest.

The support of a ground vertex is the set of marked facets containing it. Delete every support strictly contained in another and all but one vertex of any repeated maximal support. The resulting canonical complex has one vertex per maximal face of the facet nerve \(N\), and its \(i\)th original facet consists of precisely the maximal nerve faces containing the label \(i\). This only uses the lifting direction of domination. The canonical complex need not be pure. Each of the six labels occurs in at most four maximal nerve faces, because its original facet had four vertices.

## Exhaustive integer verification

[SixFourVertexFacets.cpp](SixFourVertexFacets.cpp) enumerates every antichain of nonempty subsets of six labeled indices, including the empty antichain. It keeps those covering every index in which each index occurs at most four times, and checks one representative from each orbit under all 720 label permutations. This list includes all possible inputs after dominated vertex deletion; allowing additional realizations only strengthens the check.

For each canonical realization the verifier constructs the literal signed triangle-edge boundary matrix and finds a sequence of Schur pivots equal to \(1\) or \(-1\) until the remaining matrix is zero. At each step, selecting the pivot row and column enlarges the existing physical minor by that signed factor. The zero Schur complement certifies that its size is the rational rank. An additional exact Bareiss pass recomputes the determinant on the original chosen physical rows and columns. These maximal unit minors show that the image of \(\delta:C^1\to C^2\) projects isomorphically to the selected triangle coordinates. The remaining physical triangles therefore give a basis of \(G^2\). Every triangle column has norm \(\sqrt{3}\) and there are at most 24 columns, so all minors are bounded by \(3^{12}\) and the Bareiss numerator operations fit signed 64-bit arithmetic.

Receipt with GCC 14.2.0 (Debian 14.2.0-19), exit status zero:

~~~text
g++ -std=c++17 -O2 SixFourVertexFacets.cpp -o six
./six
antichains 7828353
eligible labeled 1810324
eligible isomorphism classes 4089
unresolved 0
maximum rank 18
representatives by rank 113 179 207 322 313 355 453 330 364 347 327 215 182 118 139 55 42 8 20
maximum absolute Schur entry 1
~~~

For \(k=3\) the quotient \(G^1(B)\) is already a graph cochain quotient and the edges outside a spanning forest are a coordinate basis for any number of marked ridges. For \(k=2\), choose all but one vertex for the augmented degree-zero quotient of a nonempty \(B\). The six-facet calculation does not decide the general \(k+2\) case when \(k\ge5\).
