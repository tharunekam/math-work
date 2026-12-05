# Regular quadrilateral-free lifts over F₂ × F

Write q = 2p for a prime p. Use every element of F₂ × F_p as a class label and one copy of the ring for the fiber of each class. Two labeled vertices with class labels a, b and fiber coordinates x, y are adjacent when their classes are joined and x + y = ab. Thus the full graph has q² vertices.

The two parity layers of classes are cliques on p vertices. Join them by the identity matching and by the matching from i to i + 1. A vertex has one neighbor in each of the p − 1 other classes of its own layer. The two cross-layer matchings give it two further neighbors, for a total degree of p + 1.

For four incident class pairs, some coordinate separates both rows and both columns. For row labels with equal parity, any common opposite-layer neighbor has the field coordinate of one of the two rows, which excludes that coordinate from their common same-layer neighbors. For row labels with equal field coordinate, distinct common neighbors have different parity. When the rows differ in both coordinates, either difference between the column labels suffices. In a field, the product of two nonzero coordinate differences is nonzero. The rectangle therefore cannot give a four-cycle in the full lift. The checked class argument works with any fixed-point-free permutation in place of translation.

The pure Lean proof gives an explicit bijection with Fin((2p)²), and a bijection from Fin(p+1) to every vertex's neighborhood. The construction attains the full-ring upper bound q/2 + 1 for every prime p≥11. Its Euclidean proof of unbounded prime orders also supplies an infinite family and a concrete 12-regular graph on 484 vertices. The maximum concerns full multiplication-table lifts over the specified rings. The numeric square-root degree in the original Erdős 552(ii) is larger.

The five pure modules have fresh-import receipts from Lean 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. With this version selected through elan, run `python3 verify_local.py` in this directory. Run `python3 -I check_boundary.py` to reproduce the explicit finite graphs and all checked class rectangles.

The final Mathlib adapter takes an arbitrary finite field F, defines the actual multiplication-table relation over ZMod 2 × F, and states equality of the largest feasible full-table minimum class degree with |F|+1 for |F|≥9. Its separate hosted verdict records the status of that expression on the platform Mathlib pin.
