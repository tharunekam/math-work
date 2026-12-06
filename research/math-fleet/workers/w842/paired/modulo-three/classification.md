# Classification of edge-colorings whose induced deficits are divisible by three

Let K be a complete graph with its edges colored. For a finite vertex set S define D(S) as the number of edges induced by S minus the number of distinct colors on those edges. The following description applies to finite graphs and, by the same local argument, to infinite graphs when the condition is imposed on all finite subsets.

**Theorem.** Every D(S) is divisible by three if and only if there is a family of four-vertex blocks, any two with at most one common vertex, with the following coloring. Each block has three private colors, one on each pair of opposite edges. Every edge outside the blocks has a separate private color. In particular D(S) equals three times the number of blocks fully contained in S. For every modulus at least four, every induced deficit is divisible by that modulus if and only if all edges have different colors.

## Proof

A triangle has deficit at most two, so all triangles are rainbow. Each color class is therefore a matching. If two disjoint edges have the same color, examine their four endpoints. A color can occur at most twice on these vertices. The deficit is the number of opposite edge pairs sharing a color. It lies between one and three, hence is three. All three opposite pairs have equal colors, and the three colors are distinct. For modulus at least four, the same bounds immediately exclude every repeated color.

For modulus three, suppose some color z occurs on three edges. These edges are pairwise disjoint. For each two of them, the four cross edges joining their endpoints use two other colors, each on a pair of opposite edges by the preceding paragraph. Each of those colors touches all four endpoints. Two pairs of z-edges among the three share a z-edge. Their cross colors cannot agree, since this would give two incident edges of the same color at an endpoint of that common z-edge. Thus the six endpoints use exactly seven colors in total, namely z and six distinct cross colors. Their fifteen edges have deficit eight, a contradiction.

A repeated color consequently occurs on exactly two edges, which determine a four-vertex block. The other two opposite edge pairs on that block also have private doubled colors. Two different blocks cannot share two vertices. Their common edge would then have a unique equal-colored mate, and the endpoints of that edge and its mate determine both blocks. Every remaining edge has a color appearing nowhere else.

Conversely, a partial selection of any block contains at most one edge of each opposite pair. A full block contributes exactly three to the deficit. Distinct blocks have disjoint edge sets and private palettes. Hence their contributions add, giving the stated formula on every S.

## Finite corroboration

[classify-deficits.mjs](classify-deficits.mjs) enumerates edge-colorings up to color renaming on 4 through 8 labeled vertices, checks all induced subsets, and independently enumerates families of four-sets meeting pairwise in at most one vertex. There are respectively 2, 6, 16, 106 and 666 colorings at modulus three. At modulus four there is one at every order tested. These finite counts agree with the [recorded output](classification-report.json). The theorem itself uses only the triangle, four-vertex, and six-vertex arguments above. The [four-part construction](README.md) supplies one family of block systems to which the classification applies.
