# An additional Steiner 2-(66,6,1) design

[The explicit block table and point permutations](direction-design-1.json) give a simple Steiner 2-design on 66 points with 143 six-blocks, 52,032 complete quadrilaterals, and full automorphism group of order 12. Every one of the 2,145 unordered point pairs occurs once. The three supplied generators have orders 2, 2 and 3. The first two are the four-element translation group on the edge fibres; the third cyclically permutes its three nonidentity elements. The generated group is isomorphic to the alternating group on four letters.

This design is inequivalent to the three [Zagreb catalogue designs](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html) and the [Banakh–Hetman–Ravsky design](https://arxiv.org/html/2507.16009v5#S3.Ex1). Counting unordered four-tuples of blocks with six distinct pairwise meeting points gives the rows below. An isomorphism preserves this number.

| Design | Complete quadrilaterals |
|---|---:|
| Denniston / Zagreb 1 | 53,053 |
| Zagreb 2 | 52,884 |
| Zagreb 3 | 53,729 |
| Banakh–Hetman–Ravsky | 51,680 |
| Present design | 52,032 |

## Construction and checks

The [fourfold lift model](../catalogue-extremal-projections/edge-fibres/README.md) has six ordinary vertices and four labels on each edge of their complete graph. It gives a 66-dimensional space of binary coordinates on 32 supports. Choose a projected element acting by two 3-cycles on the vertices and allow it to cycle the three nonzero Klein translations in the lift. Solving the resulting constraints yields four coordinate planes. All four lift to complete designs. The three additional [second](direction-design-2.json), [third](direction-design-3.json), and [fourth](direction-design-4.json) tables each carry an explicit 66-point map onto the first. Thus these four outputs add one isomorphism type.

Run `node verify-designs.mjs` for a direct inventory independent of the lift equations. It tests every physical pair, develops and verifies all supplied permutations on all blocks, and counts the quadrilaterals. It also computes the full automorphism group from the labelled incidence graph. Point colors start with invariant pencil-graph square profiles. Equitable refinement uses only adjacency and previous colors. When refinement stalls, the program individualizes one domain vertex and tries every image of the same color. Every accepted map is independently checked on the physical block set. The full enumeration visits sixteen refinement nodes for each design.

These are local 66-point direction designs. The original problem asks for a complete incidence geometry on 133 points whose every noncollinear triple spans a Steiner triple system of order thirteen.
