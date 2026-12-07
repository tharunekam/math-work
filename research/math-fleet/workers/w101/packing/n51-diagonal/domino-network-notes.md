# Exact electrical-network construction search

The input consists of 38 primitive square domino layouts from the 53-board prefix-64 rectangle closure. Horizontal boundary segments determine the graph, and each tile has doubled conductance 1 or 4. All rational calculations use reduced BigInt fractions.

An orientation change updates the interior Dirichlet matrix. A bordered determinant tests the target effective conductance exactly, and Cramer's rule recovers the new heights. Ordered incoming and outgoing intervals determine horizontal offsets. Every accepted geometry has positive dimensions, distinct labels, exact bounds, pairwise disjoint interiors and exact total area.

For a board of width W and height H, the square condition is hᵀ(D⁻¹ + R)⁻¹h = 2H(H − W), with doubled conductance. The reverse 90×36 rectangle control restores the known 36-square by changing its scale-36 domino orientation.

The square searches cover all orientation subsets through four changes on 38 seed graphs and all subsets on the 22 graphs with at most 15 tiles. They preserve the existing inventory catalogue. The rectangular search covers one and two changes on all 38 graphs, accepts normalized labels up to 1,000,000, and yields 1,250 concrete rectangles. Coordinate-compressed boundary tests extract 12,679 proper whole-tile rectangles. GCD normalization and integer dilation produce 502 donors using labels at most 64.

The compressed subrectangle extractor agrees exactly with the prior integer-grid implementation on 366 retilings and 4,301 proper regions. Independent cell occupancy verifies 5,140,496 cells across the 502 normalized donor rectangles. The 149,524 four-change square cases agree exactly between the low-rank bordered determinant implementation and its adaptive full-Dirichlet screening variant.

The prefix-48 closure with 350 normalized donors reaches 3,188 states and retains its 21 square inventories. This is a finite seed and join calculation. The two 252-square complementary inventories remain open, and the complete MathOverflow theorem remains open in this worker.

The first rectangular-input development pass used the opposite sign for the effective-conductance change and was discarded before a completed result. The reverse-rectangle positive control exposed that error. The corrected source and the replay receipt are the retained versions.
