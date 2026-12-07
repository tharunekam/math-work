# The remaining sixteen-point marked boundary

All 958 ordinary sixteen-point extremizers at 335 edges have minimum pair codegree five. The historical bit order and its complete independently generated preimages are documented in `computations/sixteen/ordinary335-classes/RESULT.md`. Across the 23,712 ordinary fifteen-point graphs with 273 edges, 12,264 have maximum degree 55, 10,884 have maximum 56, and 564 have maximum 57. At 274 the analogous counts are 184 of maximum 55 and 96 of maximum 56. All eight types at 275 are 55-regular.

Suppose an uncovered pair belongs to a sixteen-point 332-edge family. A set of three independent points in its common link would allow the three missing triples through the marked pair to be inserted. Every new tetrahedron would need both marked points and two of the three chosen points joined in both old links. This would produce a 335-edge family with marked codegree three, contradicting the entire roster. Thus the complement of the common link is triangle-free. The same argument bounds its independence number by three for an uncovered pair at 331.

For a pair of twins of degree d at 332, deleting one twin gives exactly 332−d edges, and that parent's maximum degree is at least d. The three complete fifteen-vertex profiles exclude parent sizes 273 through 275. Therefore d≥60. The sum of the fourteen other deletion sizes is 11·332+2d≤14·270, so d≤64. A candidate at 332 must have a 268–272-edge fifteen-point parent with one vertex of degree 60–64.

The interval 330–332 remains open in this computation. Run `node verify.js` to replay the three degree profiles and the order-sixteen codegree profile.
