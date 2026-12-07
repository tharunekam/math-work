# A pentagon core of weight at least 109/645 per class

Let G be a finite triangle-free graph with probability weights. Suppose five disjoint sets C_0,...,C_4 each have mass at least **109/645**, and that all edges between consecutive sets in the cyclic order are present. Then G has a weighted half of unordered edge energy at most **1/50**. Equality holds precisely when its positive support is a complete balanced blow-up of C5. With uniform weights, five such sets of size at least 109n/645 imply a floor(n/2)-vertex set spanning at most n²/50 edges.

In the interpolation notation of [the initial core theorem](Balanced-pentagon-core.md), this proves the exact closed radius **t ≤ 20/129** for (1−t)c+tq. Here c has mass 1/5 on each core class, with arbitrary probability measure μ_h inside that class. The outside distribution q can include vertices in the core. The population form follows by taking t=20/129 and μ_h proportional to the given weights on C_h. The five sets then contain enough capacity for (1−t)c.

### Half choices and large class imbalance

Use the [ten physical halves](verify-balanced-pentagon-core.mjs) and the same completion of each q-vertex to its pentagon label l. Write w_l for the q-class masses. Use ordered energy Q, so the target is 1/25. When a directed nonedge (i,j) supplies the two cheapest classes for a core half, its third-cheapest class is k. The prices of i,j,k are 0,1/10,2/10. If some nonedge pair has mass at least 1/2, fill its larger and then its smaller class. The mixed saving below 1/25 is at least 3/200. Every half has ordered energy at most 1/8 by weighted Mantel. This follows directly by combining two positive nonadjacent coordinates of a vector of fixed mass, moving their combined weight to the one with larger neighbor mass. Ordered energy cannot decrease in this maximization process; the final support is a clique of at most two vertices. At mass 1/2 its ordered energy is at most 1/8. Thus the endpoint excess is at most 17/200, strictly less than (109/10)(3/200).

Suppose henceforth that every nonedge pair has mass below 1/2. Set M=max_(i,j)(2w_i+w_j−3/5) over the ten directed nonedges. For the maximum pair, choose a q-half v by filling i,j and taking the remaining mass in k. The three suffice, since their complement is a nonedge pair. Actual mixed cost is at most 1/25−M/10. If M≥17/218, the ordered endpoint excess of at most 17/200 is bounded by (109/10)(M/10). For M>17/218 the comparison is strict. Equality at the transition is handled below as well.

### The ten-policy average with physical edge densities

Write θ_lh for the q-weighted mean fraction of missing neighbors in μ_h among vertices of label l, for each h adjacent to l in the pentagon. Values on empty classes can be set to zero. Let g_lm be the actual ordered edge density between independent samples from q conditional on l,m. The within-class density g_ll is at most 1/2 by weighted Mantel. For either neighbor h of l one also has g_ll≤2θ_lh. For distinct nonadjacent labels l,m with their common neighbor h, g_lm≤θ_lh+θ_mh. These last two bounds follow because adjacent vertices have disjoint actual neighborhoods in the same core class, so their two missing-neighbor fractions have sum at least one. This step allows different outside vertices to see disjoint parts of a large core class.

For each of the ten core halves u choose v proportionally within labels, with total selected label masses y_i=w_i, y_j=w_j and y_k=1/2−w_i−w_j. Use E for the uniform average over the ten choices. Define

    D_lh = E[y_l u_h],     T_l = E[y_l²],     C_lh = 2 E[y_l y_m],

where m is the other pentagon neighbor of h. The true mean mixed cost equals 1/25−D with D=Σ_lh θ_lh D_lh. The mean ideal ordered q-half energy on the pentagon is 1/25−S, where

    S = (1/5) Σ_{unordered nonedges {i,j}} (w_i+w_j−2/5)².

The true mean endpoint excess above 1/25 is at most −S + Σ_l T_l g_ll + Σ_lh C_lh θ_lh. Both identities for the ideal costs were established by the ten-policy checker of the initial theorem.

Take K=87/8. A sharper estimate uses the surplus in K D_lh to pay for the within-class density. For each l,h put R_lh=K D_lh−C_lh. A negative R_lh costs at most its absolute value since θ_lh≤1. Each positive R_lh saves at least R_lh g_ll/2. The remaining coefficient of g_ll costs at most half of its positive part. Consequently it suffices to establish

    S ≥ Σ_l { Σ_h (−R_lh)_+ + (1/2)[ T_l − (1/2)Σ_h (R_lh)_+ ]_+ }.

The physical inequalities also justify this calculation for every polarized pair of capacities, using their averaged cross coefficients. The same physical θ and g are held fixed when expanding in barycentric coordinates. The verifier tests the displayed sufficient bound on the polarized coefficients before any mixture is taken. This gives mean endpoint excess at most (87/8)D.

### Verification of the low-imbalance region

When M≤17/218 write w_i=1/5+(17/218)z_i. Then Σz_i=0 and 2z_i+z_j≤1 for every directed nonedge. This is a bounded four-dimensional polytope. The ten row values sum to zero, hence each is at least −9. The difference of the two opposite directions on a nonedge is z_i−z_j. The nonedge graph is connected, so every difference and, by the zero sum, every coordinate is bounded.

Cut by the five signs of z_i+z_j on unordered nonedges. Every extreme point of a resulting polytope lies on four independent equalities drawn from the ten bounding rows and five cutting hyperplanes. The [integer checker](verify-large-pentagon-core.mjs) eliminates z_4 and enumerates every such basis by signed determinants. There are 136 distinct possible points. Every pair belonging to one closed sign choice is among the 2,661 tested pairs, including the diagonals. For each the checker reconstructs all ten physical label halves and checks the sufficient density bound in exact integer arithmetic. The comparison is strict on 2,365 pairs and is an equality on 296. Every w in the region is a convex combination of the normalized vertices in one closed sign choice. Linear, quadratic and constant terms are polarized in the same normalization, so the tested inequalities bound the cost for all w.

For the low-imbalance case the averaged ordered interpolated cost is at most 1/25−2t(1−t)D+t²(87/8)D. For the large-imbalance case the same inequality holds for the chosen pair using its physical mixed saving and replacing 87/8 by 109/10. The bound 2(1−t)≥(109/10)t is equivalent to t≤20/129. At least one interpolated half attains the claimed bound.

For equality, positive D in the low-imbalance case makes the comparison strict even at the terminal radius, since 87/8<109/10. If D=0, each nominal neighbor class has no positive missing fraction: every label is completely used in a policy where its particular neighbor has core mass 1/10. The positive graph then lies in the pentagon label graph. An imbalance gives the strictly negative term −S, since equality in its five squares forces w_i=1/5 for all i. At balanced masses any missing edge between positive consecutive-class vertices reduces at least one of the ten costs. The large-imbalance cases are strict except at their transition, which is included in the low-imbalance calculation. The converse for complete balanced blow-ups and the finite vertex rounding are established in [the initial argument](Balanced-pentagon-core.md).
