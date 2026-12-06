# Odd induced color deficits have a sharp six-vertex witness

In an edge-colored complete graph, let the deficit of a finite vertex set be its number of edges minus its number of distinct edge colors. If a finite set has odd deficit, one of its 3-, 4-, or 6-vertex subsets has odd deficit at most 11. Six points in the affine plane over the three-element field show that 11 is sharp. The proof below is independent of computation. A native Lean formalization and a literature assessment remain pending.

## Color classes and parity

Work on any fixed finite vertex set. A triangle using exactly two colors has deficit one. In its absence, a monochromatic two-edge path always closes to a monochromatic triangle. Each nontrivial component of a color is therefore a clique. A monochromatic four-set has deficit five. It now suffices to consider color classes whose components are isolated vertices, edges, or triangles.

Use binary membership variables x_i for the vertices, with coefficients in the two-element field. For a component B of order two or three, let p_B be the sum of x_i x_j over pairs in B. Its value is the parity of the selected edge count. Its value also indicates the presence of at least one selected edge, since the possible nonzero selected edge counts are one or three.

A color with components B has edge-count parity Σ p_B and presence indicator 1 + ∏(1+p_B). Its contribution to the deficit parity is their sum. The singleton terms cancel, leaving products of the p_B over two or more components. These products are multilinear because different components have disjoint vertices. They have even degrees four, six, and so on. Summing across all colors gives the deficit parity polynomial.

Suppose every four-set has even deficit. Evaluating on each four-set shows that every degree-four coefficient is zero.

## Six vertices containing three disjoint components of a color

Suppose that a color has at least three nontrivial components. Choose two vertices from each of three components. Its edges on these six vertices form a perfect matching of color A. The six-vertex deficit parity is the coefficient of the degree-six monomial, because the degree-four coefficients vanished. A color contributes to this coefficient precisely when it contains three components supplying two vertices apiece. On these six vertices this means that its edges form a perfect matching. Thus an even six-vertex deficit would require an even number of perfect-matching colors.

Choose a second perfect-matching color B. The two matchings are edge-disjoint and their union is an alternating six-cycle. Indeed, every component of their union is an even cycle of length at least four. Index the vertices cyclically by 0 through 5, with 01 of color A.

On four consecutive vertices i, i+1, i+2, i+3, the two outer cycle edges have one matching color and the middle edge has the other. None of the remaining three chords can have either matching color, because each matching already uses every vertex. The antipodal chord (i,i+3) cannot have the color of either distance-two chord on this four-set. Otherwise the monochromatic two-edge path would force its third triangle edge, one of the cycle edges, to have that chord color. Consequently the four-set deficit is one plus the indicator that the two distance-two chords have equal colors. Its even parity forces equality. Varying i gives a common color C for all six distance-two chords. They form two triangles on the alternate vertices of the cycle.

An antipodal chord cannot have color C. It would connect the two C-triangles, forcing all their vertices into one C-clique, contrary to the cycle edges of colors A and B. On vertices 0,1,3,4 the cycle edges 01 and 34 have different colors, and edges 04 and 13 both have color C. The remaining edges 03 and 14 have colors outside A, B, C. Even deficit requires them to share a color. The same reasoning on a cyclic shift gives the same color D on all three antipodal chords. The six-set therefore has exactly four colors A, B, C, D, and its deficit is 15−4=11. This contradicts the assumed even deficit. A six-set obtained from three nontrivial components of a color must have odd deficit.

## The bound and its sharpness

If no 3-, 4-, or 6-set has odd deficit, the preceding argument shows that each color has at most two nontrivial components. Its parity polynomial then has degree four or vanishes. Every degree-four coefficient is already zero, so the deficit is even on every subset.

Odd deficits found on three or four vertices are at most five. To bound a six-vertex witness, assume every triangle and four-set has even deficit. If a monochromatic triangle is present, an exterior vertex contributes three distinct colors different from the triangle color. A repeated color would force the corresponding edge of the triangle to have that color. An edge in the triangle color would make a monochromatic four-set. If there is no monochromatic triangle, the five incident edges at each vertex have distinct colors. In either case there are at least four colors on six vertices, giving deficit at most 11.

For sharpness, take six distinct points in the affine plane over the three-element field and color pairs by direction. Every set of at least four points determines all four directions, because each direction has just three parallel lines. A triple has one or three colors. The six-set has deficit 11, and every proper subset has even deficit. Seven affine points have full deficit 17, also with smallest odd deficit 11. An eighth anchor with separately fresh colors on its seven incident edges preserves these deficits.

## Independent finite check

Run `node verify-eight.mjs` and compare its JSON with `result.json`. The code checks the earlier eight-vertex obstruction by literal enumeration of 1,368 compatible color classes and all 98 four- and six-vertex tests. Each branch selects an unused edge-disjoint color class that toggles a currently nonzero parity entry. Exploring all 51,039 recursive nodes gives zero completions, with either full-set parity allowed. It also examines all 256 induced subsets of the seven-affine-point example with its eighth anchor. The recorded output was reproduced by executing the source in V8. These finite calculations provide a separate check of consequences of the proof.

The result concerns parity of induced edge-color deficits. It restricts this class of gadgets for Erickson's problem and leaves the underlying infinite-coloring question open.
