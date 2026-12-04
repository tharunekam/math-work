# A six-plus-seven residual is forced onto a single regular fifteen-gon circle

Consider the thirteen-diameter-endpoint case in an eighteen-site, eight-distance, general-position configuration. Take J=(0,1,2,3), K=(0,3), and the unary true-side word 2202202202220 in the six-plus-seven rank file. This word is impossible. Its two path components have hull labels A=(9,3,10,4,11,5,12) and B=(0,6,1,7,2,8) in traversal order. Each has equal true apex angles α and constant turn sign, as checked by the hull order of the successive triples. All these observations use actual unit edges, not the artificial completing edges. Therefore each component separately lies on a circle with equal angular step up to sign. The radii are equal since the diameter step lengths and angles agree. Their centers are not assumed equal.

Write x=tan(α/2). The nine positive true side angles satisfy 9α<π and in particular 0<x<1/5. The necessary fixed-rank, overlapping-rank and singleton mixed Gram equations described in the neighboring proofs give, by the [exact replay](unary15_trilateration.py), only the factor

    x^8−28x^6+134x^4−92x²+1

with a root in that interval. (The other two factors are 3x²−1 and 5x⁴−10x²+1.) This octic is exactly (1−ix)^8 Φ_30((1+ix)/(1−ix)). Hence exp(iα) is a primitive 30th root of unity; since 0<α<π/9 it must be exp(2πi/30). Thus each of the two paths consists of sites on a regular fifteen-gon, consecutive in steps of seven grid positions, after its own circle normalization. Within one component a chord between path indices i and j has grid separation min(7(i−j) mod 15, 7(j−i) mod 15). This number indexes its squared chord value on the common scale, independently of the centers.

Intersecting the actual rank intervals of internal chords of the same grid separation across both components gives the following exact correspondences: ranks (2,3,4,6,7,8) have grid separations (1,2,3,5,6,7). In particular rank six at separation five is fixed by the internal chord joining sites 0 and 8 of B. It does not require knowing B's placement.

Now fix the ring of A as the unit circle and write ζ=exp(2πi/15). After a similarity and possibly a reflection, its seven sites in traversal order are at grid exponents (0,7,14,6,13,5,12). The cross-distance ranks supply the following:
 
| Site of B | Three anchor labels of A | Corresponding ranks | Candidate on A's circle |
|---|---|---|---|
| 6 | 9,11,12 | 4,6,7 | ζ³ |
| 1 | 9,11,12 | 6,4,3 | ζ¹⁰ |
| 7 | 9,10,12 | 3,4,6 | ζ² |

Each proposed candidate has exactly the three specified distances, by the displayed grid separations. Three distinct anchors on a circle are noncollinear. A point with fixed squared distances to all three is unique in the real plane: subtracting two pairs of squared-distance equations gives two independent linear equations for its coordinates. Therefore these are the *actual* positions of sites 6, 1 and 7. They are three distinct sites of B on A's circle. Since B itself is a circular progression, its circumcircle is A's. All thirteen diameter endpoints are now on one circle.

The populated-circle bound 3h≤4d+2 excludes h=13 when d=8 and there is an off-circle noncentral point; in the circle-plus-possible-center case the original half-distance bound already holds. Thus no eighteen-site, eight-distance configuration can realize this word. It is one word, not a proof for the whole six-plus-seven partition.
