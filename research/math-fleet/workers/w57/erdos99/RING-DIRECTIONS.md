# A directional obstruction for the unit-contact components of a ring

Take a finite unit-separated planar set with attained minimum distance 1 and diameter D. Suppose its points are on the circle of radius R about the origin or have norm strictly less than r−a, where r=D/2, a>0 and R²=r²+a². If the set is a global diameter minimizer at its cardinality, one connected component of its unit-contact graph has the following property. For every unit direction e, the component contains a boundary point p with p·e≤a. The same component works in all directions. The statement follows from the half-diameter component theorem: take the center ae. Every interior point is strictly inside the ball of radius r about ae. For any point on the circle,
$$
 \|p-ae\|^2-r^2=2a(a-p\cdot e).
$$
A point of the component outside that open ball is therefore on the circle and satisfies the projection bound. [Lean formulation](lean/W57RingProjection.lean)

## Specialization to an odd regular unit polygon

Let K≥5 be odd, t=π/(2K), R=1/(2sin(2t)), D=2R cos t and a=R sin t. Suppose a feasible finite set of diameter D has its boundary sites among the vertices of this regular polygon and every other site has norm at most R−1/2. (It need not contain every original vertex.) Every component of unit contacts whose boundary sites lie in a single open arc of angular width π−2t fits strictly inside a ball of radius D/2. Choose e toward the midpoint of that arc. Its boundary points have projection greater than R sin t. For inside sites it suffices that
$$
 R(1-\cos t+\sin t)=\frac{1+\tan(t/2)}{4\cos t}<\tfrac12 .
$$
Indeed t≤π/6, cos t≥√3/2 and tan(t/2)≤tan(π/12)=2−√3, with 3−√3<√3. Consequently, if the above arc condition holds component by component, global minimality is impossible. The arcs and their midpoints can differ between components. An empty boundary subset also satisfies the condition.

For a 1-separated arrangement inside the circle that originally contains **all** K ring vertices, the half-unit margin holds automatically for every nonvertex site. For a point of radius u∈[R−1/2,R], pick a ring vertex within angle 2t. The squared distance is at most
$$
 (R-u)^2+2Ru(1-\cos(2t))
 \le \tfrac14+4R^2\sin^2t
 =\tfrac14+\frac{1}{4\cos^2t}\le\tfrac{7}{12}<1 .
$$
The margin remains valid for retained interior sites after a replacement. Newly inserted sites must satisfy it independently, or else the general shifted-ball criterion must be checked on them directly. If the resulting diameter is already less than D, it is already an improvement; the directional test treats equality.

For example, it suffices that the boundary vertices in each component lie in a cyclic block of at most (K−1)/2 consecutive vertex labels: its angular span is at most π−3π/K, which is strictly less than π−π/K. The unit edges within a component may pass through the interior or connect opposite pieces of a retained boundary arc. The criterion depends on the directions of all boundary vertices the component reaches. A component containing a longest diagonal's two endpoints, or winding widely around the boundary, can fail the strict arc test. In particular this does not dispose of a full connected ring, or establish that an arbitrary triangle-free optimal configuration admits a suitable exchange.

Prior local exchange results for rings distinguish contacts on each half of a retained wall. The geometric test here applies directly to the global optimality of the resulting feasible configuration with its own contact graph. To obtain a strict same-cardinality improvement of an original minimizer from a replacement with at least as many sites, take an equal-cardinality subset first. If its minimum separation is greater than one, normalization already improves its diameter if appropriate; in the remaining equality case the stated criterion applies. [Prior exchange lemmas, section 7.1](https://github.com/factory-ahmet-demirbas/erdos99-reduction/blob/6ac62e9246e8433fd5cec887b956282201c992be/writeup/waves-4-to-9.md)
