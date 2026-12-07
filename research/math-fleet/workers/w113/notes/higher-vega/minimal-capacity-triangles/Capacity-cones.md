# A complete eleven-dimensional cone of sparse-half weights

On the literal Vega16 support \(S=56286\) let \(C=\{1,3,4,6,7\}\), a physical pentagon, and let \(u_C\) be its uniform probability vector. Take any nonnegative probability vector \(y\) on \(S\) with \(y_1=0\) and with every independent set of \(S\) of mass at most \(2/5\). For **all** real \(0\le t\le1\) and all such \(y\), the original capacities
\[
                         w=t u_C+(1-t)y
\]
have a physical half of unordered energy at most \(1/50\). Allowing arbitrary zero or coincident capacities is part of the statement. The constant is sharp at \(t=1\). The domain is eleven-dimensional in the twelve occupied coordinate sites and includes weights of independence ratio strictly between \(3/8\) and \(2/5\), beyond the previous full-polytope bound at \(3/8\) for this core. The three physical isomorphism copies inherit the same result. A homomorphism into one of them carries the result back whenever the pushed-forward capacities belong to this cone.

One can test membership without solving for unknown coefficients. Use \(t=5w_1\); require \(w_i\ge w_1\) for each \(i\in C\), and \(w(I)+(2-|I\cap C|)w_1\le2/5\) for every maximal independent set \(I\) of \(S\). Together with \(w\ge0,\sum w_i=1\), these are exactly the displayed domain. For example, mix the apex in equal proportion with the arithmetic mean of the 48 normalized vertices of the facet \(y_1=0\). This gives positive mass on all twelve sites and independence ratio \(63/160\).

## Geometric coverage

Clipping the simplex against the maximal independent-set constraints produces 156 integer-coordinate rays up to normalization, including 48 rays on the coordinate face. The achievability argument joins the apex to a pulling triangulation of this face, giving 311 eleven-dimensional simplices. At any face choose the lowest-index vertex. Cone from it to every facet not containing it, repeating the procedure in those facets. Each proper facet of a face is obtained by intersecting with an original defining equality; the code keeps the inclusion-maximal proper sections which omit the chosen vertex. This yields the entire convex hull by the ray from that vertex through each point. All 311 terminal simplices have twelve vertices. Nine require a single exact midpoint bisection, giving 320 final closed simplices.

## Arithmetic on the physical graph

The [independent verifier](verify_capacity_cones.mjs) reads every [original rational portfolio](proved-capacity-cones.json), the original 41-edge predicate from the registered adjacency masks, and the actual rational capacities at every corner. On each leaf there is a probability distribution of denominator one million on policies which select valid physical halves simultaneously at all twelve corners. There are 5,007 policies counted over the 320 leaves. The verifier reconstructs the selected coordinates from the fixed full/zero/one-partial enumeration and checks boxes, exact half mass, nonnegative probabilities of sum one, and all 78 unordered mixed coefficients per leaf.

More explicitly, if \(v_r/S_r\) is a capacity corner, each selected half has the form \(x_{kr}/(2S_r)\). For every corner pair \(r,s\) the actual integer tests are
\[
    25\sum_k p_k x_{kr}^{\mathsf T}A x_{ks}
                     \le 4\cdot10^6 S_r S_s,\qquad \sum_kp_k=10^6 .
\]
There are 24,960 verified inequalities. At an arbitrary convex combination choose the same barycentric combination of each policy's corner halves. It still fits the physical capacities, its mass is exactly one half, and the expected unordered energy is at most \(1/50\) by summing those inequalities against the products of the barycentric coordinates. Therefore some policy attains the required bound. The standalone checker uses integer arithmetic on the recorded witnesses and requires no pricing algorithm or floating-point optimization. The [geometric routine](capacity_geometry.mjs), [search](search_mixed_selectors.mjs) and [subdivision implementation](refine_capacity_cells.mjs) are retained separately. The other regions of the full twelve-site capacity polytope are outside this particular cone.
