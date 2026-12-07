# Affine tests on the unit and diameter directions

Let a finite planar placement have attained minimum distance one and diameter $D$. For each nonzero pair vector $z$, put $m(z)=z^2/|z|^2$ in complex coordinates. This unit complex number records the direction modulo sign. Let $U$ be the moments of the unit pairs and $T$ those of the diameter pairs.

The placement minimizes the diameter, after normalizing the minimum distance, among all its nonsingular affine images if and only if the convex hulls of $U$ and $T$ intersect. In particular this intersection is necessary at every global minimizer, including configurations with isolated sites and arbitrary numbers of contact directions.

Every real-linear operator on the plane has the form $L(z)=az+b\bar z$, with $a=(L(1)-iL(i))/2$ and $b=(L(1)+iL(i))/2$. Its squared directional ratio is
\[
r_L(z)=\frac{|Lz|^2}{|z|^2}=|a|^2+|b|^2+2\operatorname{Re}\bigl(a\bar b\,m(z)\bigr).
\]
This is affine in $m$. If the convex hulls share $m_0$, then $\min_U r_L\le r_L(m_0)\le \max_T r_L$. The transformed minimum squared separation is at most $\min_U r_L$, and its squared diameter is at least $D^2\max_T r_L$. Normalizing proves the claim in this direction. The same inequality holds for singular maps when the transformed placement still has positive minimum separation.

If the hulls are disjoint, compact convex separation supplies $c\in\mathbb C$ such that $\max_T\operatorname{Re}(\bar c\,m)<\min_U\operatorname{Re}(\bar c\,m)$. The map $L_\varepsilon z=z+\varepsilon c\bar z$ has squared directional ratio $1+2\varepsilon\operatorname{Re}(\bar c\,m)+\varepsilon^2|c|^2$. For sufficiently small positive $\varepsilon$ this is an invertible map. Finiteness and the strict slack at all inactive pairs imply that every transformed minimum is attained by an old unit pair and every transformed maximum by an old diameter pair. The strict separation gives a strictly smaller normalized diameter. The case $D=1$ has $U=T$ from the definitions.

There is also a direct route from the formal first-order necessary condition in the upstream reduction. For a threshold $s$ strictly between the two directional support values, assign velocity $v(p)=c\bar p-sp$. Then
\[
\langle z,v(p)-v(q)\rangle=|z|^2\bigl(\operatorname{Re}(\bar c\,m(z))-s\bigr),\qquad z=p-q .
\]
All unit derivatives are positive and all diameter derivatives are negative, contrary to the pinned first-order theorem. [Erdős 99 canonical reduction, no_contracting_velocity](https://github.com/lefttosolve2/open-math-agents/blob/08673a086d873c7356819d670227d6bc3c7516d8/reductions/Erdos99.erdos_99.R2.lean)

Because every moment lies on the unit circle, the convex-hull criterion is a finite directional test. Two disjoint finite sets of circle points have intersecting hulls precisely when two points from one set alternate cyclically with two from the other. Indeed an intersection of the two convex polygons without crossing edges would put a vertex of one in the other's hull, impossible by strict convexity of the disk. This argument includes a pair of intersecting nondegenerate chords; a singleton can only meet the other hull at a shared direction. Thus either a unit pair is parallel to a diameter pair, or the two families supply four alternating projective directions. For example, two unit directions with every diameter direction strictly in the same complementary projective arc fail the test.

## Excluding one or two contact directions at large cardinalities

A separate consequence of the diameter-chord count applies to the original optimizer. In any triangle-free minimizer $A$ with at least three sites there is a unit-connected subset $C\subseteq A$ of the same diameter carrying at least $D$ distinct unordered diameter chords. This is the previously checked theorem W57.ChordCount.exists_connected_core_with_many_diameters.

The unoriented unit directions of such a $C$ cannot lie in a closed projective arc of angular width $\pi/3$. Orient all edges into that arc. At a vertex, two outgoing neighbors would be at distance at most one, by the cosine rule. A strict inequality violates separation and equality would close a unit equilateral triangle. The same holds for incoming neighbors. Each oriented edge projects positively on the bisector of the arc. These facts and connectivity make the finite graph a single directed path: indegree and outdegree are at most one, and a directed cycle cannot increase a fixed linear projection. A singleton cannot have positive diameter.

Any two oriented steps of this path have positive inner product. Extending any nonempty consecutive segment of steps by a step strictly increases its resultant length, as follows by expanding the squared length and summing the positive inner products. Hence precisely one unordered pair, consisting of the two ends of the entire path, attains the diameter of $C$. The chord count then gives $D\le 1$. A separated set of diameter one with at least three sites has every pair at distance one and so contains a unit triangle.

Suppose that an arbitrary triangle-free minimizer has at most two unoriented unit directions, represented by two unit vectors $u,v$. The preceding argument implies their smaller projective angle $\theta$ exceeds $\pi/3$. Choose signs so that $\theta\le\pi/2$. Telescoping steps along paths in the selected $C$ puts every displacement between its sites in $\mathbb Zu+\mathbb Zv$, of covolume $\sin\theta\ge\sqrt3/2$. Applying the checked cyclic spacing theorem to the oriented diameter vectors of this $C$, with integer chord count at least $D$, gives $D\le35$. The packing bound $n\le (\pi/(2\sqrt3))(D+2)^2$ then yields $n\le1241$, as in W57Optimizer35. This argument only needs the two-direction assumption on the selected diameter-rich component. Consequently a triangle-free global minimizer with $n\ge1242$ must have at least three unoriented unit directions in its original placement.

The affine test characterizes obstructions from global linear transformations. The cardinality corollary additionally uses the diameter-rich core and the determinant gap. Neither result excludes optimizers with three or more unrestricted unit directions.
