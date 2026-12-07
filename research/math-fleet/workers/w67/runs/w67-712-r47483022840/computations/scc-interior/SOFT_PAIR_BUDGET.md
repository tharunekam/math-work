# Continuous pair budgets from uncovered weighted rectangles

SECOND_ORDER.md (d175b72458e8c03520419d8649e95470770b79a4) establishes that a square avoiding both same-side endpoint faces must pay at its remaining two faces, and gives the resulting weighted residual rectangle charge. The bounds here allocate this charge to the actual endpoint marginals, subtract the other type, eliminate the unknown selected-middle mass by the Hessian, and derive individual forced labels.

Use the notation of HEAVY_PAIR_COVER.md for A vertices a,b with exclusive opposite incidence classes I,J. Put X=mass(I), Y=mass(J), T=max(X,Y), F=F_ab for the full weight of selected opposite labels on the A pair, and m=min(p_a,p_b). No heaviness assumption is made. Remove from I,J every label k for which {a,b,k} is selected. Let the removed masses be u,v and the remaining masses L=X−u,R=Y−v. One has u+v≤F because the exclusive classes are disjoint.

Each remaining (i,j) forces {a,i,j} or {b,i,j}; the other two faces have been removed as options. Distinct pairs contribute p_i p_j to distinct face costs at a or b. Write D_a=∑_{c≠a in A}p_c F_ac for the full AAB contribution to g_a, and similarly D_b. Thus

    LR ≤ g_a−D_a+g_b−D_b ≤ g_a+g_b−(p_a+p_b)F.

The expansion LR=XY−Xv−Yu+uv gives LR≥XY−TF. Consequently

    XY ≤ g_a+g_b−D_a−D_b+T F,
    XY ≤ g_a+g_b+(T−p_a−p_b) F.

If XY>g_a+g_b, the denominator T−p_a−p_b must be positive and yields F≥(XY−g_a−g_b)/(T−p_a−p_b). These cuts can force a positive price even when every individual opposite pair product fits both A marginals. Other pair prices in D_a,D_b may be replaced by their independently obtained lower bounds. At stationary points the Hessian bound 8F≤3E_ab, with E_ab the total marked distinguishing B weight, gives the fully scalar condition

    8XY ≤ 6(I_a+I_b)−3(r_a²+r_b²)+3 max(T−p_a−p_b,0) E_ab.

Subtract any known lower bounds on the other-pair contributions (with factor eight) on the right. When T−p_a−p_b<0, retaining a nonnegative lower bound on F improves the zero term. All of this is symmetric between the parts.

There is also a forced-label consequence for individual opposite marginals. For each remaining i∈I, its R mass of partners requires distinct ABB faces {a,i,j} or {b,i,j}. Each costs at least m p_j at i, so mR≤g_i. For each remaining j∈J, mL≤g_j. In particular if an upper bound F≤H is known, all i∈I with g_i<m max(Y−H,0) and all j∈J with g_j<m max(X−H,0) must be selected AAB middles. Their mass sum is another lower bound on F, and they may be selected before solving the remaining pair cover. The stationary choice is H=3E_ab/8; the local budgets at a and b sometimes give tighter H.

Run `node verify_soft_pair_budget.mjs` and compare with `soft_pair_budget_receipt.json`. On the complete small diagram and minimal-cover catalogue used by HEAVY_PAIR_COVER.md, all 147560 pairs in 25180 weighted configurations satisfy the inequalities. The simple scalar lower bound was positive on 3977 pairs and exceeded the product-threshold minimum on 1264, including 1187 where that minimum was zero. The exact coupled residual gave a positive bound on 50590 pairs. SoftPairBudget.lean supplies five scalar implications; checking with pinned Lean/Mathlib is pending.
