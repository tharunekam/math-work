# Sparse halves near a regular Vega16 population in an arbitrary triangle-free host

Let a finite triangle-free graph carry any nonnegative vertex weights of total one. Suppose that sixteen disjoint nonempty vertex classes induce a complete blow-up of the original sixteen-site Vega graph, in physical order. Set

    c = (1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1)/62.

If the weight of each class i is at least (26/27)c_i, then a physical half of unordered energy at most **224093/11209104 < 1/50** exists. The same statement holds with a single marked vertex per class. Vertices and edges outside the marked classes can be arbitrary subject to triangle-freeness.

Select a normalized measure u on these classes in proportions c, with (1−t)u dominated by the original capacity w, at t=1/27. Scale each class population internally as needed. Then w=(1−t)u+tq for a normalized nonnegative residual q, possibly with some mass remaining inside the marked classes.

Every vertex sees an independent subset of marked class labels. Two different adjacent labels are joined completely; a common neighboring vertex meeting both would make a triangle. Vertices inside a marked class also see an independent set of labels. Consequently A(u,q)≤21/62 for the ordered bilinear adjacency form, since the largest independent-set mass of c is exactly 21/62. The finite replay enumerates every independent subset of all sixteen sites. It finds sixteen extremal sets, precisely the original open neighborhoods.

The measure u admits complementary halves s and u−s of equal unordered energy 35/1922. Pull an original optimum back in the marked class proportions. Equality of the complementary costs follows from the weighted regular degree 21/62 at u. For each of these two halves choose (1−t)s+tq/2 and its analogous expression with u−s. These are feasible halves of w. Their mean unordered energy is bounded by

    (1−t)^2·35/1922 + t(1−t)·21/248 + t^2/16
      = (280+742t−61t^2)/15376.

Indeed the mean of the two first selectors is u/2, giving the stated mixed bound. The unordered energy of q is at most 1/4 by weighted Mantel, so taking q/2 costs at most 1/16. For completeness, let d_i be the q-weighted neighbor mass and E the unordered energy of q. Every edge ij has d_i+d_j≤1, because its two open neighborhoods are disjoint. Summation with weights q_i q_j gives sum_i q_i d_i²≤E; Cauchy–Schwarz gives sum_i q_i d_i²≥(2E)², whence E≤1/4. At t=1/27 the expression is exactly 224093/11209104, strictly smaller than 1/50. At least one of the two actual selectors meets the same upper bound. The general displayed polynomial also applies at any t∈[0,1] for which the class lower bounds (1−t)c are available.

In the special case of a fixed original graph with freely perturbed capacities the independent r=2/31 result in `Two-unit-regular-ball.md` applies. The present population statement also includes arbitrary ambient vertices.

Run `node verify-regular-ambient.mjs` to check the original graph degree, complete independence census, complementary actual center minima and strict endpoint rational arithmetic. The independently audited center minimum and all minimizing faces are bound to e6492e22f32dd6b84e77d84fe0eb7c8ab406511c.
