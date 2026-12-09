# Seven secondary diameter endpoints on at most six distances

Let a fifteen-point, at-most-eight-distance board lie in a nineteen-point planar configuration with at most nine distances and at most one distance occurring on at most nineteen pairs. Suppose the fifteen-site diameter graph has cover number four and exactly seven endpoints. Then at least seven different distances occur **among those seven endpoints**.

The sole endpoint graph in the complete diameter-block census is an odd seven-cycle. Its vertices in cyclic convex order are joined by step three. A subset of at most six distances on those seven sites occurs in the external six-distance catalogue, seven-distances/certificates/L7.json at commit 8c970143bd3ad3daa185e199a86cc5b365028025. The program enumerates all 4,667 retained words, all proposed diameter labels, and every order of their other distinct lengths. Exactly 48 marked words have the required seven-cycle. Convex monotone ranks, exact angle identities, the forbidden seven-circle theorem and the principal positive Gram tests leave nine marked words. For each of their remaining orders, combine all mixed \(3\times3\) Gram minors based at one pin. Each row is cubic in the positive consecutive gaps of the **squared** distance ranks. Gaussian elimination and strict feasibility of the resulting linear system in the 56 cubic monomials exclude a ninth word. Dropping positivity constraints when exact Fourier elimination becomes too large can only retain an extra order.

## Recovering the possible metric spectra

Use one surviving rank order to choose coordinates \(g_1,\ldots,g_6\) on the six-dimensional distance vector space, given by consecutive differences of the six squared lengths. Every cumulative sum from \(g_i\) through \(g_j\) is nonzero on a genuine realization, because all pair labels are distinct and positive. This nonvanishing holds for every real order, even if the chosen coordinate order is different. Thus a single algebraic recovery per catalogue word suffices.

Row-reduce the homogeneous cubic Gram relations. Let \(U,V\) be the lists of free monomials at degrees three and four, where the quartic relations come from multiplying every cubic row by each gap. Exact rational matrices \(C_j\) satisfy \(g_j U=C_j V\) at every realization, viewing the evaluations as column vectors. If the free dimensions differ, a left-kernel vector of \(\sum_{k=i}^j C_k\) is a cubic identity after multiplication by the nonzero length difference \(\sum_{k=i}^j g_k\). Retain that identity and repeat. For row 1388 the initial dimensions are twelve and thirteen; this step reduces both to six. The remaining seven words already have matching dimensions. No assumption about radical ideals or finding all components of a symbolic polynomial system is used.

Choose a linear form \(L\) for which \(C_L\) is invertible. That form cannot vanish at a genuine nonzero distance vector: invertibility would force all quartic basis values, hence all quartic values, to vanish. Each matrix \(C_j C_L^{-1}\) acts on \(U\) by the scalar \(g_j/L\). Multiplication by the matrix of each nonzero consecutive sum therefore preserves the inclusion of the genuine vector in the image, even when powers of that matrix lower the image dimension. The checker verifies the terminal subspace is invariant under all six maps. Normalize again by the largest old label, the prescribed diameter. A small multiplication matrix yields a univariate characteristic polynomial, and exact identities between its powers and the other five matrices give polynomial expressions for every original length. Cayley–Hamilton and the polynomial identities are checked using rational arithmetic. This is a necessary description of every physical metric, including every real embedding, regardless of which of its remaining orders was used in the linear change of coordinates.

| Catalogue row | Irreducible degree(s) of the spectral parameter | Maximum in each full eight-distance field search |
| ---: | --- | --- |
| 411 | 2, 3 | 10, 8 |
| 1312 | 8 | 8 |
| 1388 | 6 | 10 |
| 2703 | 4 | 8 |
| 2894 | 4, 4 | 8, 8 |
| 3470 | 4 | 9 |
| 3607 | 6 | 8 |
| 4117 | 7 | 8 |

## Adding the other sites

All eight surviving seven-pin words have six old lengths. A new site sees at most two fresh lengths in an eight-distance board. Unless it is a three-pin circumcenter, at least three of its seven spokes are old because four fresh spokes are the most two fresh values can cover without a triple. Thus the previous calibrated observer bank, which permits a larger candidate set, contains every new site. The characteristic-zero fiber check verifies every generator coincidence and every label coincidence involving its pin spokes in the chosen field reduction. A new observer with entirely old spokes would create an eight-site six-distance subconfiguration, already forbidden in the nineteen-site ambient board. Keep the candidates with one or two different fresh spokes and count all compatible extensions with the eight-distance budget. The maximum in the table is ten. In particular fifteen sites are impossible.

The exact input words, spectral polynomials, all six rational-coordinate polynomials, simple prime roots and fiber checks are in seven-endpoint-six-distance.json. Replay with Node.js on seven-endpoint-six-distance.cjs, passing the external repository's seven-distances directory. This is an ordinary exact classification relative to the published input list. The unrestricted Erdős problem has no complete Lean proof in this packet.
