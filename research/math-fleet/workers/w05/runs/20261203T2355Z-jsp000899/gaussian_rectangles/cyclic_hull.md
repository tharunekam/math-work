# A rectangle plus a square at sixteen points

Let A and B be the vertex sets of a rectangle and a square in the Euclidean plane, respectively. Write S for the Minkowski sum {a+b : a∈A, b∈B}. If S has sixteen distinct sites and no three collinear points, then it has at least eight positive distances. This includes a pair of squares, arbitrary real side lengths, arbitrary relative angle and scale, and arbitrary translations.

## The eight outer vertices

More generally, let S consist of the sixteen subset sums of four nonzero planar vectors. Translate the common center to the origin. The centered sums are then (±u₁±u₂±u₃±u₄)/2. If two generating directions are parallel, the sites 0,uᵢ,uⱼ in the original subset-sum coordinates are either collinear distinct sites or two coincide. Hence under the hypotheses all four directions are distinct as unoriented lines.

The convex hull of S is the sum of the four generating segments. For a supporting direction not perpendicular to a generator, the corresponding support vertex is obtained by selecting the sign of each scalar product with that direction. As the direction rotates, each of the eight distinct critical directions is crossed once. At each crossing the support vertex changes by one nonzero generator and a new edge occurs. The hull thus has exactly eight vertices. Opposite hull vertices correspond to opposite sign choices.

Let R be the largest norm of a point of S. Since S is centrally symmetric, the diameter is 2R. Equality in the triangle inequality shows that its only edges are pairs {u,−u} with |u|=R. Each such u is an exposed vertex of the convex hull because the supporting line of the radius-R circle perpendicular to u meets the disk only at u. The diameter graph is therefore a matching on some of the eight hull vertices. A hypothetical sixteen-site, seven-distance set in general position has vertex-cover number at least four in each distance graph, by the thirteen-site classification and the regular 13-gon extension argument in `../eisenstein/odd_polygon_extension.md`. The diameter matching must contain four edges, so all eight hull vertices lie on the circle of radius R about the center. This cyclic-hull restriction holds for all four generators.

## Applying the circle condition

Take the rectangle generators u=(a,0), v=(0,b), where a,b>0. Relabel and reverse square generators to write w=c(cos θ,sin θ), z=c(−sin θ,cos θ) with c>0 and 0<θ<π/2. Parallel sides have already been excluded. All coordinates in this paragraph are centered. The top horizontal edge has midpoint (v+w+z)/2. Its endpoints differ by u and are equidistant from the origin, so its midpoint has zero scalar product with u. This gives c(cos θ−sin θ)=0, requiring θ=π/4.

The edge supported in direction z is parallel to w. Its midpoint is (−u+v+z)/2 because z·u<0, z·v>0 and z·w=0. Its endpoints are equidistant from the origin, so the midpoint has zero scalar product with w. Since z·w=0 this gives −a cos θ+b sin θ=0. Substitution of θ=π/4 yields a=b.

In fact θ=π/4 alone contradicts the hypotheses. The two square vertices w and z in the original, uncentered coordinates differ by the nonzero horizontal vector w−z. Holding the vertical generator fixed, the four sites w,z,u+w,u+z are horizontal translates of one another. All are distinct by the sixteen-site hypothesis. This gives four collinear points. The preceding argument uses the classification of thirteen-point six-distance sets in its vertex-cover step.
