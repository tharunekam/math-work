# A single double-circle comparison at a primary polygon corner

Let A,B,C be successive vertices of the convex polygon of diameter endpoints, with the point B between A and C in the boundary order. Suppose an outsider u is at the penultimate distance L from all three. Suppose A,B have a common diameter mate V, while B,C have a common diameter mate W. Assume D/L≤2/√3. Then either V=W, which is impossible, or V and W have identical diameter neighborhoods away from themselves.

The adjacent sides AB and BC are shorter than the diameter in the diagrams used here. More generally, a diameter along the boundary of the endpoint hull would force every diameter to touch one of its ends, contrary to the primary cover bound of five. Thus these sides have length at most L, as required by the double-circle estimate.

To see this, write β=∠ABC. Since the ray BV is inside the polygon angle at B, β≥∠ABV. The triangle ABV is isosceles, so cos(∠ABV)=|AB|/(2D)≤1/2 and β≥60°. The circumcircle of ABC has radius L, centered at u. Consequently sin β=|AC|/(2L)≤1/√3. These facts imply β>120°. The cosine rule gives |AC|≥sin(β/2)(|AB|+|BC|), since the extra squared term is cos²(β/2)(|AB|−|BC|)². Therefore |AB|+|BC|≤2D/√3≤4L/3.

Apply the double-circle comparison with common base B to obtain |VW|≤(D/L−1)(|AB|+|BC|)/√3≤4(D−L)/(3√3)<D−L. Any site at distance D from just one of V,W gives |VW|≥D−L by the reverse triangle inequality. If V=W, the circles centered at V and u would contain all three of A,B,C, already impossible because their radii differ.

The code checks that the input pair of sides actually consists of the two polygon edges incident with B, and that the terminal output has a distinguishing diameter neighbor. The budget receipts are split into four files per orbit. The disjoint counts in the JSON apply the frequency cap first, the three-common-points test next, and the polygon-corner test last. These are necessary-condition tests on aggregated outsider multisets.
