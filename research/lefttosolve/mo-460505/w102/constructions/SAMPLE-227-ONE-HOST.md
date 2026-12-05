# A forbidden defect for sample 227

Consider the translation-invariant Steiner triple system model on the additive group of 2,187 points. A specified defect `D[d]` fixes the third point on every pair of difference ±d. If the pair is x, y, the third point is `D[d] − x − y`. Every noncollinear triple in the proposed completion must generate a 27-point plane.

For bare sample 227, assigning `D[980] = 30` leads to a contradiction. The proof uses the remaining assignments from the rooted one-factorization alone. It applies to any first host that prescribes this value and to all descendants of that host.

1. The noncollinear triples (0, 120, 729) and (1823, 1860, 1741) generate fragments of six known points each. They share 120, 1860 and 1298. Applying known pair joins to their nine-point union forces 19 further distinct points.
2. The planes containing these two triangles are distinct, since a single plane has only 27 points. Their three shared points are collinear. Otherwise the shared noncollinear triple would generate a 27-point plane contained in each and make the two planes equal.
3. The three collinear points have group sum 2. Translation invariance and exponent three give the same sum for every translated line. This fixes defect 2 on projective directions 1293, 1294 and 1295. Together with the original defect 0 on the vertical direction, these assignments put the third point of every one of the 36 pairs of the set {0, 1, 2, 1293, 1294, 1295, 1740, 1741, 1742} back in that set.
4. It contains the noncollinear triple (0, 1, 1293). Its hull has at most nine points, contradicting 27.

Run `python verify-sample-227-one-host.py --inputs . --bare-defect` from the constructions directory (Python standard library). The complete JSON on standard output has SHA-256 `1b704b10989c0d79ce31c848c9efce072cdf8a41ca28721455cea339cb6c487b` and includes all 19 additional joins. The verifier also checks all 36 pairs. [Bare-defect certificate](sample-227-bare-defect-certificate.json) · [Verifier](verify-sample-227-one-host.py)

The pinned signed census has 4,212 possible first hosts on orbit 0. Six prescribe the obstruction, at one-based indices 1, 2, 1405, 1406, 2809 and 2810. The other 4,206 need further tests. Every extension of the historical case 1 is excluded, including the 87 prefixes that passed the earlier local screen. These calculations concern the specified family. The unrestricted upstream existence problem remains open. [Census and ordered case digest](sample-227-first-host-template.json)
