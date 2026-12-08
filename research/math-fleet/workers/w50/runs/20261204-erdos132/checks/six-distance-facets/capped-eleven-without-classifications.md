# An eleven-point five-distance set with multiplicities at most thirteen is regular

Let A consist of eleven distinct points of the Euclidean plane. Suppose at most five distances occur among its unordered pairs, and every distance occurs at most thirteen times. Then A is the vertex set of a regular eleven-gon. This proof uses equality of squared distances, signed polynomial identities over the integers, elementary plane geometry, and finite enumeration. It uses no published classification of small configurations.

The 55 pairs force all five distances to occur. Call a set of vertices sparse if it uses at most four of them. The previously completed seven-pin computation proves that A contains no sparse set of seven vertices. Its exact lower and upper recurrences and the final sixteen signed obstructions are in [the seven-pin proof](no-capped-eleven-with-seven-anchor.md).

## Six sparse vertices cannot extend to eleven

Choose six ordered sparse pins. The lower calculation from the seven-pin proof gives 111 possible words for their fifteen mutual distances, up to vertex and hue permutation. The pins are not collinear, since on six points of a line the distances from one extreme to the other five are distinct. The six distances from any further point to the pins identify that point uniquely: two points with the same six distances would put all six pins on their perpendicular bisector. Thus the five additional points give five distinct base-5 star codes. Each seventh point on these pins must realize all five hues. Every restriction to seven vertices anywhere in A must do the same.

For each of the 111 words there are 15,625 six-spoke codes, giving 1,734,375 choices. Discard a choice if a hue has zero or more than thirteen occurrences on its 21 edges. For every four original pins, the induced five-vertex chart must be one of the 678 certified charts on at most five hues, up to reordering. For every five original pins, if the induced six-vertex chart has at most four hues it must be one of the 111 certified charts. These tests leave 77,231 single stars.

The 770 retained single stars are explicit finite lists in the 111 banks. The other 76,461 have explicit injective vertex and hue maps to obstructed charts. In 76,456 cases the obstruction uses six vertices and in five it uses seven. There are 5,850 source words. The exact certificates have degrees three (5,826), four (23), and five (one). The last word is `000011232324124`; its quintic identity has 39 summands.

Take two different retained stars on the same bank in increasing order and choose their joining hue. There are 30,745 cases. The disjoint counts in the next table follow the order of the tests.

| Test | Cases |
|---|---:|
| Some hue has more than thirteen pairs | 9 |
| Some seven vertices use at most four hues | 2,518 |
| A five-vertex subword fails the certified five-vertex catalogue | 24,391 |
| A six-vertex subword uses at most four hues and fails the certified six-vertex catalogue | 156 |
| A different six-pin choice fails the complete single-star test | 1,727 |
| Retained labelled pair | 360 |
| A further signed Gram obstruction | 1,584 |

For the last row, 1,567 cases contain one of 129 additional six-vertex source words. Seventeen are discharged on the eight vertices themselves. The 146 signed identities contain 3,227 summands. The single and pair stages together use 5,974 distinct source words after identifying their 22 duplicates. All 78,045 injective maps in the two stages were independently checked by comparing every edge hue after transport. The signed obstruction in each source is a nonzero integer times a product of positive squared lengths or nonzero differences between distinct squared lengths. Its expansion is an integer polynomial combination of mixed 3-by-3 determinants of the twice Gram matrix of differences of planar vectors. Those determinants vanish by rank at most two. Each polynomial identity was checked term by term in a second, exponent-vector representation using integer coefficients.

The retained 360 labelled pairs form 351 unordered graph edges across the 111 banks. The numbers of increasing cliques of orders 0 through 5 are 111, 770, 351, 159, 90, and 36 respectively. All 36 five-cliques belong to bank 110. Running through every permitted choice of their ten joining hues produces 180 full assignments. Each contains at least fourteen pairs of one hue among the 55 edges, contrary to the assumption. Thus A has no sparse six-vertex subset.

The exterior source tables L7 and L8 supplied proposals for the 770 stars and 360 labelled joins. The independent complement certificates prove that those lists contain every possible extension; no assumption that the proposed words are realizable is needed. Tables on nine or more sites do not occur in this argument.

## The diameter graph

Let a diameter have length D. A site at distance D from another site is extreme: it is on the boundary of the radius-D closed disk around the other site, and strict convexity excludes it from the convex hull of the remaining sites. Thus all diameter endpoints have a strict convex cyclic order. Any two diameter segments with four distinct endpoints must cross. Otherwise they are opposite sides of their convex quadrilateral; the sum of its diagonals is strictly larger than the sum 2D of those opposite sides.

Insert the remaining isolated sites at any positions in the circular order of the diameter endpoints. Number the resulting positions 0 through 10. Every two diameter edges now share an endpoint or have strictly alternating endpoints. Every six-position subset contains a diameter edge, since absence of D would give a sparse subset. These two properties force exactly the eleven pairs whose endpoint indices differ by five or six. To check this, consider all 55 candidate edges and all 462 subsets of six positions. For a currently chosen edge family pick an as-yet unhit six-subset with the fewest compatible internal edges. If there are none, the family is impossible; otherwise branch on a compatible internal edge. The independent 46-node search, using disjoint branches, has 34 impossible leaves, eleven split nodes, and one complete solution. The formal variant with overlapping branches visits 100 nodes and proves the same conclusion by implications for arbitrary edge predicates. No general diameter-graph classification enters the finite search. All eleven positions are consequently extreme.

Write the convex vertices p₀ through p₁₀ counterclockwise, with subscripts modulo 11. Each side pⱼpⱼ₊₁ has a common opposite diameter neighbour pⱼ₊₆, so this neighbour is on its perpendicular bisector. The bisector meets the polygon in the segment from the side midpoint to the opposite neighbour. The open segment is interior; strict convexity and the fact that its endpoints belong to different faces make these the boundary intersections. For 1 ≤ k ≤ 4 and j=i+k, pᵢ lies on the boundary arc strictly on the same side of this bisector as pⱼ. Hence |pᵢ−pᵢ₊ₖ| < |pᵢ−pᵢ₊ₖ₊₁|. This is the eleven-vertex specialization of the elementary bisector argument in steps 1–2 of the [Amit–Claude diameter-cycle proof](https://github.com/alonamit1729/planar-distance-sets/blob/f60293a1805d5574a842e128c09d9d1d884dc78c/seven-distances/paper/seven-distances.tex).

For every i the five consecutive forward chords thus exhaust the five global lengths in increasing order. In particular all sides have the same length and all step-two diagonals have the same length. The triangles formed by consecutive triples are congruent by side-side-side, so the polygon has equal interior angles as well as equal sides. It is a convex regular eleven-gon.

Two capped eleven-site deletions from a saturated twelve-site word with six hues of masses 1,13,13,13,13,13 are therefore regular eleven-gons sharing ten points. Their circumcircles coincide since they share at least three noncollinear points. Once the circle and one vertex are fixed, the regular eleven-gon on that circle is fixed, contradicting the distinct deleted endpoints.

## Verification references

| Part | Fixed source or receipt |
|---|---|
| Positive banks and clique replay | `9adfd4859b135cd9cbf6e068f6e878713c6335fa`, `10dc2144fb4751c722d2a6571a60ee547740f154` |
| Complete single-stage target list | `d140561de6f004ffdd4125a9d9e7c7b1c0d208b0` |
| Pair dispositions and identities | `ff3f4ed3f64785b84418baa29a94ede6bc2570d1`, `3f5060a38c35f09d3c5fe2600229636fe3fad515` |
| Signed cubic shards | `2ea103c3fabae5de4b7102e64d4b6f408c008372`, `1bb159a9b2acd8216f7cedd3de287e9afbf2e854`, `befcf4a91e0cd84d516c1b905999e596a2c1ffc5`, `bcf942045a71d094c759ceb06843948f140270af` |
| Higher degrees | `2f49a6f88014da3837f2cd54050395a9d880a9f5`, `e9a22c05030cc43f41e7ad6870be6173cda524ad` |
| Independent physical maps | `7fca139188f3708ad1155ed732c8d21799aed14f` |
| Clique and diameter theorem sources | `562e6965eb982de9b36fa618e896b2ceaffa8c5b`, `6db02a8c18c140cc95ac225fafb301e3a1568e9d` |
| Stock Lean endpoint grade | [Run 48074019620](https://github.com/tharunekam/math-work/actions/runs/48074019620) |

The certificate calculations above have exact integer replays. Full native integration of the new six-pin implications into the original canonical statement is an outstanding formalization step.
