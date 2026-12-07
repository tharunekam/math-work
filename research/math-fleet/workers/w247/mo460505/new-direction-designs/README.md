# Two additional Steiner 2-(66,6,1) designs

[The explicit block table and point permutations](direction-design-1.json) give a simple Steiner 2-design on 66 points with 143 six-blocks, 52,032 complete quadrilaterals, and full automorphism group of order 12. Every one of the 2,145 unordered point pairs occurs once. The three supplied generators have orders 2, 2 and 3. The first two are the four-element translation group on the edge fibres; the third cyclically permutes its three nonidentity elements. The generated group is isomorphic to the alternating group on four letters.

A second, [Klein-four design](klein-four-design.json) has 51,460 complete quadrilaterals and full automorphism group of order four. Its 143 blocks also cover every one of the 2,145 point pairs exactly once. The [construction and replay](CONSTRUCTION.md) recovers both examples from the same finite-field equations.

Both designs are inequivalent to the three [Zagreb catalogue designs](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html) and the [Banakh–Hetman–Ravsky design](https://arxiv.org/html/2507.16009v5#S3.Ex1). Counting unordered four-tuples of blocks with six distinct pairwise meeting points gives the rows below. An isomorphism preserves this number.

| Design | Complete quadrilaterals |
|---|---:|
| Denniston / Zagreb 1 | 53,053 |
| Zagreb 2 | 52,884 |
| Zagreb 3 | 53,729 |
| Banakh–Hetman–Ravsky | 51,680 |
| Alternating-group design | 52,032 |
| Klein-four design | 51,460 |

## Construction and checks

The [fourfold lift model](../catalogue-extremal-projections/edge-fibres/README.md) has six ordinary vertices and four labels on each edge of their complete graph. It gives a 66-dimensional space of binary coordinates on 32 supports. Choose a projected element acting by two 3-cycles on the vertices and allow it to cycle the three nonzero Klein translations in the lift. Solving the resulting constraints yields four coordinate planes. All four lift to complete designs. The three additional [second](direction-design-2.json), [third](direction-design-3.json), and [fourth](direction-design-4.json) tables each carry an explicit 66-point map onto the first. Thus these four outputs add one isomorphism type.

Run `node verify-designs.mjs` for a direct inventory independent of the lift equations. It tests every physical pair, develops and verifies all supplied permutations on all blocks, and counts the quadrilaterals. It also computes the full automorphism group from the labelled incidence graph. Point colors start with invariant pencil-graph square profiles. Equitable refinement uses only adjacency and previous colors. When refinement stalls, the program individualizes one domain vertex and tries every image of the same color. Every accepted map is independently checked on the physical block set. The full enumeration visits sixteen refinement nodes for each alternating-group table and five for the Klein-four table.

A separate [exact section search](SECTIONS.md) found no thirteen-direction Steiner section in either design. Thus each supplies an additional isomorphism type of Steiner 2-(66,6,1) design, and neither can be a point pencil of the requested 133-point geometry. The [support obstruction](SKELETON-OBSTRUCTION.md) also excludes every fourfold pentagon-and-net construction of this kind, regardless of the fibre labels.
