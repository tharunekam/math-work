# A seven-point anchor forbids capped eleven-point five-distance extensions

Let S⊂A be seven and eleven distinct planar sites respectively. Suppose S has at most four distances, and A has at most five positive distances, each occupying at most thirteen unordered pairs. An exhaustive finite contradiction is given below. Only equality of squared distances and the vanishing of mixed order-three Gram determinants are required. No real-coordinate classification of the seven-point sets is assumed.

Label squared distances of A injectively by the integers 0,…,4, using unused names freely. Because a color class contains at most thirteen pairs, four colors do not suffice to cover all 55 pairs of A. The labeling of any chosen smaller set can be extended to the global palette.

## The lower equality words

A word records the color of each unordered pair, in site-lexicographic order. Work up to arbitrary permutations of the sites and of the realized color names. There are 24 four-site roots on at most six colors after removing the impossible one-color equidistant four-site word, including 21 on at most four colors, and 23 on at most five colors.

Given representatives at order m, augment each by every restricted-growth vector for the incoming star. Require every deletion of another site to have a previously retained m-site type, then take the minimum orbit representative. All physically realizable point sets are retained by this rule unless one explicitly listed impossible word is removed. Restricting this recurrence gives:

| Requested upper order | Palette | Representatives at upper order before removal | Retained | Removed |
|---:|---:|---:|---:|---:|
| 5 | 4 | 502 | 269 | 233 |
| 5 | 5 | 944 | 678 | 266 (includes the preceding 233) |
| 6 | 4 | 4,946 | 111 | 4,835 |
| 7 | 4 | 37 | 36 | 1 |

Every row removed here has an explicit mixed-Gram certificate, including the one-color four-site case. The seven-site rejection is `000112013312233201123`. The remaining 36 seven-site roots include 2 three-color and 34 four-color equality words. Their physical realizability is immaterial; they cover every genuine seven-site anchor.

## The upper extensions

Keep the seven base vertices ordered as in one of the 36 words. A new site's star to the seven pins is an integer in [0,5⁷), its low-order base-five digits giving the edge labels at the pins in order. The procedure tries all 78,125 stars for every word, including both possible names of a new color on three-color anchors. Remove a star if an inherited color already has fourteen edges, if a five-site subword is outside the 678 five-color table, or if a six/seven-site subword using at most four colors is outside the corresponding 111/36 table. This leaves 5,557 labeled stars. The 208 entries in the supplied small bank suffice: each of the other 5,349 contains an explicitly impossible six-site subword.

Next take each unordered pair of retained stars (repetition allowed) and all five possible colors for its joining edge. After enforcing the inherited cap, there are 2,730 cases. Every one outside the list of 198 retained pairs has an explicit impossible six-site subword. These two stages require in total **477** distinct six-site obstructions using at most five colors. Of them, 7 use three colors, 76 use four, and 394 use five. Their checked injective site and color maps account for 12, 843, and 7,026 rejected extensions respectively. All 7,881 rejected charts have explicit six-site embeddings; every obstruction in the catalog is used. Thus the larger published five-color six-site catalogue supplies no hypothesis of this argument. All 477 impossibility certificates are independently generated and checked directly.

The 198 pairs are distinct even after forgetting the label of the edge joining the two new sites. No pair has two equal star codes. Regard the pairs on each seven-site base as the edge set of a graph whose vertices are its surviving stars. Four more planar sites would give a clique of four distinct vertices in one of those graphs. Across the 36 graphs there are only **21** unordered four-cliques. In every one a color already occurs at least fourteen times on the original 21 edges and the 28 edges from the new points to the old pins, without counting the six edges between the new points. This contradicts the cap. A separate literal hereditary enumeration, retaining the edge labels throughout, gives seven cases for a three-point extension and zero for four.

The entire algebraic proof bank has 5,580 explicit identity records (5,543 cubic, 36 quartic, one quintic) with 85,821 signed minor summands. A mixed certificate equates a nonzero scalar times a product of nonzero colors or differences of different colors to a linear combination of mixed planar Gram minors. The identities were constructed by fraction-free elimination and exhaustively checked again by an independent six-permutation determinant expansion. This is exact source-level verification. Stock Lean grades of the lower pages, their physical interpretation, and the full case-coverage bridge are tracked independently. The direct 44-model cyclotomic enumeration remains an independent check of the same conclusion.

Combining this result with the hull and diameter-graph argument in `capped-eleven-from-seven.md` proves the claimed eleven-point rigidity from ordinary convex geometry, finite equality-word checks and the six additional nine-cycle obstructions. The older external seven-point geometric classification can hence be removed from the argument.

[Complete lower-bank integers](https://github.com/tharunekam/math-work/commit/5888488b26a00ceea05b686250ee2ba5a878503a) · [Extra exact identities](https://github.com/tharunekam/math-work/commit/3edf8b65b8316dfa972ff34de5d36682a77d3d8f) · [Upper check](https://github.com/tharunekam/math-work/commit/7242aa36e236ea2ff0ee71f8c9a369d924c46a6b) · [All embeddings](https://github.com/tharunekam/math-work/commit/b47467450cc17b4c6f74c36aa418316e5e80f5d9) · [Exact receipt](https://github.com/tharunekam/math-work/commit/6d923876adf37e52ba47e140d8c05727c732cb2d) · [Four-clique Lean source](https://github.com/tharunekam/math-work/commit/821aa2364cace6fdbcf427e5e28533e0dc12f605).
