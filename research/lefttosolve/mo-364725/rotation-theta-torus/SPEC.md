# Rank-two order-three monodromy on a 7-torsion Moore fiber

Let Θ be the graph of three oriented edges e0,e1,e2 from vertex u to vertex v. Subdivide every edge of the target Θ once at its private midpoint. For the source, subdivide each of the three edges into eighteen segments. Map the 0th source edge along the following nine oriented target edges (two segments per edge) and define the other two images by cyclic rotation of all edge labels.

```text
+0, -1, +0, -2, +0, -1, +0, -2, +0.
```

This is a well-defined nondegenerate simplicial graph map fixing u and v, commuting with cyclic rotation of the three paths. In target edge coordinates it sends e0 to (5,−2,−2) and rotates that vector for e1,e2. On the integral cycle lattice of Θ, namely the vectors whose three coordinates sum to zero, it acts as 7I.

For the fiber use the order complex of the disjoint source and target nonempty face posets, with each source element below those target faces containing its image, together with one new element c above all source elements (and incomparable to every target element). It is the simplicial mapping cylinder union a cone on the source graph subdivision, attached along their common central graph. Retraction of the cylinder to the target identifies the resulting homotopy type with the cofiber of the displayed map. Thus its sole reduced integral homology is H1=(Z/7)². The rotation gives a genuine simplicial automorphism fixing c. It acts on H1 by the order-three rotation R of the rank-two augmentation lattice; det(I−R)=3.

Build the regular-cell three-edge time mapping torus of the simplicial fiber and its rotation as in the reflection construction. Glue the last interval to the first by R, then cap the time section through c using a triangular disk. Use the order complex of all nonempty cells as the exact physical simplicial model. The capped torus has zero reduced integral homology by the Wang sequence since I−R is invertible on (Z/7)² and the attached disk kills the single infinite cyclic class of the time direction.

The model before subdivision permits the algebraic rank-two test [7I | R−I]. The only possible pair of columns independent modulo 7 consists of the two rotating columns, which have rank one modulo 3. All maximal minors have gcd one but no unit. A physical simplicial certificate must independently test the actual tetrahedron boundary, without confusing this reduced coordinate presentation with geometric simplex rows. The new section disk barycenter lies in no old tetrahedron, so a full physical unit row minor also supplies a fixed-apex completion in this particular model.
