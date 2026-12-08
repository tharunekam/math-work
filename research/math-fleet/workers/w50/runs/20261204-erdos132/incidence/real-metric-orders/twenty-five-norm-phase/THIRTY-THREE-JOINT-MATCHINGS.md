# Two large residue digits at 33 extras

The root profiles below all require eight inner colours, with seven ordinary colours having ≥L=n+1 pairs each. Write E for the number of root-internal pairs. The common shortest ordinary colour together with the diameter D carries at most E−6L pairs.

| Other root digits | A | B | n | E−6L | Minimum joint shortest+D on the fixed eight-hexagon palette |
|---|---:|---:|---:|---:|---:|
|2|15|19|36|55|68|
|2|16|18|36|52|66|
|2|17|17|36|51|66|
|1|16|19|36|69|72|
|1|17|18|36|67|72|
|four singletons|16|19|39|51|72|
|four singletons|17|18|39|49|72|
|five singletons|16|19|40|45|72|
|five singletons|17|18|40|43|72|

No 14-site ordinary subset is possible. Such a subset forces its common seven physical colours to be the lattice palette or the regular-fifteen palette by the published seven-distance classification and stable torsion. The B sites include two sites missing D by the diameter-endpoint bound in THIRTY-THREE-SMALL-DIAMETER-COVERS.md. The exact two-anchor replay `node seven-lattice-one-longer-distance.mjs 14 19` forces the new larger square to be 16 at each size 17–19. The interval replay `node regular-fifteen-and-hexagon-diameter-extensions.mjs regular 14 19` permits only 14 and 15 sites. Nineteen is an exhaustive diameter edge cap by the plane diameter theorem since B≤19. On the fully specified eight-hexagon spectrum, `node regular-fifteen-and-hexagon-diameter-extensions.mjs hexagon 14 19 --combined` allows either anchor to meet D and gives minimum joint shortest+D counts 19,23,27,33,39,45 at sizes 14–19. The last column adds those bounds for A and B. The same contradiction excludes the all-distinct normalized model for B, since the earlier distinct-digit classification EIGHT-DISTANCE-CLASSIFICATION.md forces the eight-hexagon palette at size ≥17. This calculation uses no unrestricted eight-distance model classification.

Both A and B therefore have D-vertex cover sizes at least A−13 and B−13. Each contains a diameter edge, so the external-edge crossing argument makes each D graph bipartite; König's theorem gives the same lower bounds on the matching numbers. Split all three parent groups at the least internal displacement valuation attained by B, which realizes all eight colours. Reuse the bounds and scalar enumeration in THIRTY-TWO-EXTRAS-COMPLETE.md. The 16-or-more occupied child case with child repeats requires more than the available seven top hues by the earlier stable distinct-support bounds. Take both the singleton and split possibility for the third digit when it has size two. Further root singletons contribute no inner pairs.

The exact joint replay `node thirty-three-joint-diameter-matching.mjs` produces these numbers.

| A,B,n | Scalar profiles | Remaining k=1 | k=2 | k=7 | Final survivors |
|---|---:|---:|---:|---:|---:|
|15,19,36|131|0|17|0|0|
|16,18,36|141|6|28|0|0|
|17,17,36|129|8|17|2|0|
|16,19,36|100|0|12|1|0|
|17,18,36|105|2|9|3|0|
|16,19,39|11|0|2|0|0|
|17,18,39|6|1|1|0|0|
|16,19,40|0|0|0|0|0|
|17,18,40|0|0|0|0|0|

For k=1, all nontrivial children are matched D pairs; diameter triangles would conflict with D in the other parent. Four marked D children in a support of eleven or more force at least eight cross colours by FOUR-MARKED-SEVEN-COLOURS.md; six or more D-marked children are already impossible on seven cross colours at any support. Every retained k=1 profile triggers one of these bounds in B.

For k=2, if a four-point child occurs, its squared ratio is 3 or the regular pentagon ratio (the square is excluded by torsion). At ratio 3, the allowed four-point child has one D edge and maximum D-matching one. The equilateral triple of D is excluded by the external D edge. At the pentagon ratio, the four-point child has three D edges and maximum matching two. With two, three, or four child sites the explicit admissible pairs (maximum matching, D edge count) are respectively {(0,0),(1,1)}, {(0,0),(1,1),(1,2)}, and either {(1,1)} or {(2,3)}. The same first two lists safely include any unrestricted ratio if no four-point child occurs. For each large parent, discard choices with six marked children or five marked children and any extra occupied digit, by the full-line/off-line congruent-segment results. At ratio 3 and a parent with ≥4 children, two four-site short rhombi require ≥6 true cross hues between them. Four disjoint children cannot be equidistant in F25, so another nonempty norm bank would bring the cross count above six. Sum all possible remaining D-edges and ordinary short edges across child digits, allowing the tiny root an unrestricted ordinary pair if intact. The lower bound L on the single deep ordinary colour and the upper bound E−7L on D eliminate every profile.

For k=7, the B children have only one cross colour. They occupy at most three distinct residue digits, since an equidistant set in the anisotropic affine plane has size at most three. At least one child has three real sites. Any two sites outside it would have all three on the intersection of two circles, impossible. Consequently exactly one site is outside the child. The other B−1≥16 points lie on its circle and determine at most seven distances, but each point on a circle has at most two neighbours at a given distance, so the circle can contain at most fifteen.