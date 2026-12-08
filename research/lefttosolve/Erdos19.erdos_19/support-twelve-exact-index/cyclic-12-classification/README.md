# Cyclic twelve-colorings

Among the 8,931 support-twelve geometries in the obstruction census, 8,870 admit a twelve-coloring in which the color of each ordinary pair is the sum of its endpoint labels modulo 13. The remaining 61 have explicit unrestricted twelve-colorings in the adjacent certificate directory. All 2,494 rank-eleven obstruction geometries admit a cyclic twelve-coloring.

A bijection labels the thirteen points modulo 13. Write h for the point outside all large lines. The twelve ordinary pairs through h have twelve distinct colors. Their omitted color is twice the label of h. Subtracting the label of h from every point label, and then multiplying every label by the reciprocal of the resulting nonzero label of point 0, normalizes the labels of h and point 0 to 0 and 1. Both operations simply permute the colors and preserve the pair-sum rule. In the normalized chart the omitted color is 0. Thus every pair with opposite nonzero labels belongs to a large line. These six pairs form a perfect matching in the graph on the twelve supported points whose edges are all pairs contained in large lines.

For any such matching, the partner of point 0 is labeled 12. Assign the other five matched pairs to the five complementary residue pairs and orient them. There are exactly 5! times 2^5, or 3,840, normalized labelings. The remaining test assigns colors 1 through 12 to large lines, forbidding intersection with any line of the same color.

| Number of large lines | No perfect matching | Perfect matching, no coloring |
| --- | ---: | ---: |
| 7 | 6 | 1 |
| 8 | 17 | 12 |
| 9 | 10 | 12 |
| 10 | 3 | 0 |

The 36 zero-matching examples include a vertex deletion leaving more odd components than deleted vertices. Each odd component would require a different matching edge to a deleted vertex. The other 25 examples have 1,170 perfect matchings in total. Both searches rejected exactly 4,492,800 normalized labelings. One search enumerates matchings, then assigns opposite labels and computes the available colors at each point. The other places the residue pairs in order and explicitly inserts every unblocked ordinary pair into its color class before testing the large lines.

From the parent directory run:

```sh
python cyclic-12-classification/verify-cyclic-twelve.py certificates
python cyclic-12-classification/replay-exclusions.py
```

The first command checks each positive coloring, its point labeling and the partition of all 8,931 source indices. The second independently compiles the two C++20 searches and checks every finite exclusion and stated Tutte barrier. Each positive JSON row stores its zero-based index in the unrestricted twelve-color manifest, its point labels in vertex order, and the large-line colors in original mask order.

`CyclicShadowNecessity.lean` proves the matching implication for any normalized labeling and any family of large lines. The Lean 4.33.1 kernel accepted `matching_of_cyclic` with the three standard axioms. The signed finite data and the two exhaustive programs supply the classification on the enumerated configurations.
