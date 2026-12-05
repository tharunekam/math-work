# What two connected components can leave after tree contraction

Consider a physical top boundary with two components of its ordinary adjacency graph and ridge valence at most three. Select a spanning tree of each component and orient its columns by the tree signs. The two quotient coordinates are the signed sums on the two trees. A pair of residual rows of determinant ±1, together with the two trees, is an actual full-column unit minor. In an integral-acyclic complex the whole residual row lattice is primitive and has rank two, since the original top boundary is split injective over the integers and the tree differences are primitive.

Up to the sign of an individual row, its possible nonzero residuals are
`(0,1), (1,0), (0,2), (2,0), (0,3), (3,0), (1,2), (1,−2), (2,1), (2,−1)`.
A two-entry row belongs to an ordinary component and gives zero or a doubled axis. A triple either belongs to one component or has a pair in one component and a singleton in the other. For the paired component its signed contribution can be zero or a double. A degree-one row gives a unit axis.

For fixed tree signs the complete list of possible primitive supports with no unit pair breaks into two types, up to interchanging axes.

- If neither unit axis appears, none of the other eight types has a unit determinant with any other. A multiple axis gives divisibility by 2 or 3. Two mixed rows have absolute determinant 0, 3, 4, or 5.
- If the unit axis (1,0) appears, every other row must have second coordinate 0, ±2 or ±3. Primitivity then forces both absolute values 2 and 3 to occur. In particular a physical pure triple in the second component is necessary. Any row of second coordinate ±1 would itself finish the construction.

The program exhausts all 1,024 normalized supports, computes the gcd of all actual two-row determinants, and tests each determinant for absolute value one. Exactly 231 supports have gcd one and no unit pair. There are 33 inclusion-minimal supports in ten signed-coordinate orbits and three inclusion-maximal supports in two orbits. The maximal representatives are the eight types omitting both unit axes, and the seven types `(1,0),(0,2),(2,0),(0,3),(3,0),(1,2),(1,−2)`. Row ordering, repetitions, and row signs leave these tests invariant.

For a geometric search, whenever physical mixed triples of both distributions (two in A and one in B, and one in A and two in B) occur, cancelling the doubled contribution in either of the two rows makes their determinant ±1 for those trees. Indeed the product of the singleton contributions in the determinant remains a unit. This provides a constructive test using paths in the signed ordinary graphs. Pure unit rows in one component can also be eliminated with a tree there before treating the other component as a restricted simplicial subcomplex.

This calculation concerns a specified pair of trees. Changing a tree can change the residual types. A maximal unit minor could also omit more tree edges and use more than two exceptional rows. No unit-free simplicial example follows from the enumeration. To replay, run `python3 trivalent_two_components.py` in this directory.
