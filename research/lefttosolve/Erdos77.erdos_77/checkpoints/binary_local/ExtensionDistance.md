# Critical Ramsey extension neighborhoods

Fix a red/blue coloring on `m` labeled old vertices. A word specifies the red neighbors of one new vertex. Let `F` be the set of words whose one-vertex extensions avoid a red K_k and a blue K_l.

## The two new vertices

Assume m+2 reaches R(k,l). Choose any two words A,B in F and adjoin their new vertices simultaneously. If the joining edge is red, every forbidden clique must be red and must contain both new vertices. The other k−2 vertices form a red clique in A∩B. Choosing a blue joining edge forces a blue clique of order l−2 in the intersection of the complements. The two witnesses occupy disjoint subsets of the old vertex set. Consequently

    Hamming(A,B) + (k−2) + (l−2) ≤ m.

For k,l≥2 with k+l>4, an admissible word excludes its complement. In a maximum-order Ramsey avoider, switching only the incidences at any fixed vertex therefore creates a forbidden clique.

The earlier W16 file SingleFlipPacking.md §1 uses the same common-clique test for two radius-one edits. RamseyPairExtension.lean uses the prior ExtensionPatterns.lean extension on Option V twice. It states the graph theorem for arbitrary words and asymmetric orders with the pinned SimpleGraph.classicalRamsey. Its four named audits await the dedicated native checker.

## From distance to number of feasible words

Write t=k+l−4. Suppose 1≤t≤m+1. Form a cycle in the binary cube by flipping the m coordinate bits in order twice. Advancing m steps complements the current word. Label an admissible word +, its complement −, and any remaining word 0. The distance bound gives graph distance at least t between opposite signs. Starting from a +, take the first − on the way to its antipode and the last preceding +. At least t−1 successive positions between them are zero. Their antipodes form another t−1 zero positions. At most m−t+1 cycle positions carry +. The abstract cycle theorem passed pinned Lean at source 58f84b57e67c6cd664609d0bb86d9e4437af7b01f802268a3f6a27746fb69c91.

Translate the fixed cycle by each cube word. Every word occurs exactly 2m times among the resulting indexed walks, hence

    2m · |F| ≤ 2^m · (m−t+1).

At exponential m and logarithmic t the improvement over half of the cube has relative size (t−1)/m. The finite inequality gives no positive fractional loss that persists at those scales. The Erdős 77 growth limit remains open in this lane.

## Exhaustive finite checks

`check_extension_distance.py` uses Python's standard library. It checks every family of binary words for m≤4 against the cycle count. For actual graphs it generates every labeled avoider of the indicated orders by hereditary last-vertex extension, considers every possible new-neighborhood word, and checks every ordered pair of feasible words for both forced cliques and the Hamming bound.

| Forbidden orders | Old order | Old labeled avoiders | Feasible ordered pairs | Largest family | Largest distance |
|---|---:|---:|---:|---:|---:|
| (3,3) | 4 | 18 | 12 | 1 | 0 |
| (3,4) | 7 | 13,842 | 40,320 | 3 | 4 |
| (4,3) | 7 | 13,842 | 40,320 | 3 | 4 |

For (3,4), on old edge mask 924808 the two admissible red-neighbor masks 14 and 21 disagree at four of seven coordinates. Their common red-neighbor mask 4 has one vertex, their common blue-neighbor mask 96 has two, and the latter two vertices form a blue edge. This attains the distance bound exactly. Edge (i,j), i<j, is encoded by bit j(j−1)/2+i. The JSON records complete-enumeration fingerprints and the symmetric blue-red example.
