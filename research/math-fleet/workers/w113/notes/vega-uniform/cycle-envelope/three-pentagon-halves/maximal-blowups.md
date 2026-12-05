# All induced five-cycle blow-ups in the thirteen-vertex Vega graph

Of the 8,192 vertex supports, 324 induce a blow-up of a five-cycle with all five classes nonempty. There are 66 such supports on five vertices, 148 on six, 94 on seven, and 16 on eight. Exactly 42 are inclusion-maximal. Each record supplies a cyclic class number from zero through four for every original vertex. On its indicated support, adjacency holds exactly when these class numbers differ by one modulo five. The verifier checks every ordered pair.

On each support, distribute mass 1/5 arbitrarily inside each class. Every real half projects by summing its masses within the five classes, preserving total mass and unordered edge energy because each block is complete or empty. A half on the quotient lifts by selecting the same fraction of available mass throughout each class. The minimum thus equals the balanced-cycle value 1/50 throughout the product of five class simplices. The general real projection and attaining-half construction are formalized in `BalancedFiveCollapse.lean`.

| Unordered class sizes | Normalized weight set | Maximal supports |
|---|---|---:|
| 2,2,1,1,1 | Square | 22 |
| 3,1,1,1,1 | Triangle | 4 |
| 3,2,1,1,1 | Triangular prism | 8 |
| 2,2,2,1,1 | Cube | 8 |

These 42 products include weights on every smaller five-cycle blow-up. A pentagon in the smaller support represents all five classes on both supports. Their restrictions therefore agree up to a cyclic relabeling or reversal, so extending by zero preserves the five class masses. Every selection of one vertex in each class is an induced five-cycle. The verifier checks that the product of the five class sizes equals the number of contained pentagons and checks each contained pentagon against all five classes. Independent choices inside the five classes express any such weighting as a mixture of balanced pentagons.

This proves sharpness throughout the 42 products and exhausts every support of this specified graph which is an induced five-cycle blow-up. The separate equality criterion on weightings involving at most three pentagons also rules out equality on each of the other supports occurring in that family.

Run `node check_cyclic_fibres.mjs C00PrimitiveGuard.lean cyclic-fibres.json`. The checker reconstructs the complete enumeration from the immutable original graph source. Unused vertices receive class zero, and the real collapse theorem requires adjacency preservation only on support.
