# Independent review of the isolated two-face exclusion

The [two-face calculation](../deep-theory/odd-pair.md), SHA-256 \(\mathtt{e2fcbc907e6b8d884e2aa5c2661eddf364aa963b20b7f556ea98c2783d6c7da8}\), proves that no left translate of the specified union of two native hexagons is a whole distance sphere at any odd modulus \(n>2\). The conclusion concerns this exact translated set. A sphere may have additional vertices whose contribution changes the boundary multiplicities.

If \(P=L_d\), symmetry of the generating set gives \(P^{-1}=P\). A union of full native faces is closed under right \(s\), so inversion of \(Ps=P\) gives \(sP=P\). Left multiplication by \(s\) preserves all right edges and has no fixed point because \(s\ne1\). It pairs the outside vertices with exactly \(j\) distinct neighbors in \(P\), for every \(j\). Any left translate of a proposed pattern has the same outside multiplicities as that pattern. Thus an odd multiplicity excludes every translate without assuming inversion symmetry of the pattern in its displayed placement.

I independently multiplied \(R=ST\) and evaluated the two sets \(TSR^i\{I,S\}\) and \(T^{-1}R^i\{I,S\}\), \(0\le i<3\). For each resulting point I generated all three right neighbors, removed points in the union, and counted distinct neighbors of the resulting outside vertices. Direct integer arithmetic reproduced both displayed matrix lists and the reflection sending each list to its counterpart. The union of the faces and their boundaries has projective representatives with all absolute entries at most three. For \(n\ge7\), two listed points equal up to sign modulo \(n\) have their integral sum or difference entrywise divisible by \(n\), with absolute entries at most six. They already agree up to sign integrally. Every finite neighbor is a reduction of a listed integral neighbor, which proves preservation of multiplicities at *all* these moduli.

| Modulus | Size of the two-face union | Outside vertices with one neighbor | Outside vertices with two neighbors |
|---|---:|---:|---:|
| 3 | 6 | 0 | 3 |
| 5 | 12 | 8 | 1 |
| At least 7 | 12 | 10 | 1 |

At 3 the faces coincide. The last column always violates the necessary evenness condition, including the small cases checked by direct modular multiplication. At even moduli bipartiteness independently excludes a horizontal face.

The auxiliary paired-face conclusion also holds. If a whole face lies in \(L_d\) for \(d>0\), its two face edges use two same-layer neighbors at each vertex. The remaining incident edge must lead to a predecessor. Horizontal faces therefore cannot share vertices. For \(R=\langle r\rangle\), any left coset of \(R\) in \(R\cup Rs\) other than \(R\) would be disjoint from \(R\) and equal to \(Rs\). Since \(s\in Rs\), this would give \(sR=Rs\), forcing \(R\) normal and \(|\langle r,s\rangle|\le6\). The quotient has order at least 12. Hence only \(R\) occurs as a left \(R\)-coset in that face. Its left stabilizer is exactly \(R\), and the stabilizer of a translated face is conjugate to \(R\). The involution \(s\) cannot stabilize one of these faces, so it permutes the complete horizontal faces of a sphere consisting of such faces in pairs.

The [independent program](review-tails.py) and [machine receipt](tail-review-receipt.json) record the matrix checks. This exclusion supplies a necessary condition on a whole sphere and gives no sign comparison for general odd-modulus layers.
