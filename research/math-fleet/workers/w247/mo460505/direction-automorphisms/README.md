# Rigid 133-block direction packings and exact order-three companions

The two 133-block constructions both have trivial automorphism group. Their degree counts already distinguish them up to isomorphism. The numbers of directions of degrees 10, 11, 12 and 13 are (3, 11, 29, 23) for the design-2 repair and (3, 10, 31, 22) for the design-3 repair.

Color all direction vertices alike and all block vertices with a second color. At each step replace a vertex color by its former color together with the sorted multiset of colors of its incident neighbors. A direction automorphism induces an automorphism of this bipartite incidence graph and preserves every successive color, by induction. In each 133-block witness, round three assigns 66 different colors to the 66 directions. Every direction is therefore fixed. Since all physical rows denote distinct six-subsets, every row is fixed as well. This proves rigidity and rules out every nonidentity cyclic symmetry on these positive partial examples.

For the two separate 130-block witnesses in `two-planes-order-three`, the same refinement has 24 direction colors, with largest class of size three. Direction 2 belongs to a three-element class. Repeating the refinement after giving direction 2 its own initial color yields 66 distinct direction colors in both tables. Its point stabilizer is thus trivial. Orbit-stabilizer bounds the entire automorphism group by three, and the explicitly checked order-three permutation in each witness meets the bound.

Run `node refinement.mjs ../two-planes-133/design-2.json` or substitute another witness. A third argument of 2 distinguishes direction 2 in the order-three cases. The receipt lists every final direction color class and the progression of partition sizes.
