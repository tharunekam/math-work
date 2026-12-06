# Involution-fixed weights of the W160 graph

For every heavy weight invariant under the graph involution (0 1)(2 5)(3 4)(6 7)(8 9), a half of mass 1/2 has ordered-edge energy at most 1/25. The bound is attained by (8,8,0,0,0,0,8,8,4,4)/40, whose minimum was independently computed in the neighboring invariant-weight-slice directory. This proof covers all real weights in a four-dimensional section. It adds no whole cell of the original nine-dimensional triangulation.

## Finite reduction

Restrict the original heavy-polytope inequalities to the common weights on vertex orbits. The coordinate bounds and the mass normalization give a bounded polytope. With five orbit weights, four independent active rows of the restricted homogeneous inequalities together with the mass equation determine every vertex. The reader checks all 330 selections from eleven distinct rows using exact Bareiss integer determinants. It obtains fourteen extreme points.

In any positive-dimensional face, its facets are the maximal proper intersections with the original supporting rows. For a vertex v of the face, cone from v over subdivisions of all facets omitting v. An interior ray from v reaches one of those facets, and the finite closed union of cones also contains boundary points. Applying the same rule recursively with the least-index vertex gives fifteen four-dimensional simplices. Two further edge bisections produce seventeen certified cells. This construction needs only a covering for the energy proof.

Each policy consists of one extreme feasible half at each vertex of its cell. Barycentric interpolation gives feasible halves in the entire cell. The reader checks the positive integral probability weights and every pair of polarized endpoint costs. Their weighted means are at most 1/25, hence some interpolated half meets the target at every point. The 87 retained policy rows require 255 exact inequalities. In the integral normalization total capacity is 15360 and each half has mass 7680. All costs count both orientations of each original edge.

Run `node verify.mjs`. The reader recomputes graph automorphisms, exact extreme points and the full recursive face covering from the authenticated original polytope. A positive number of unresolved cells results in a nonzero exit status.
