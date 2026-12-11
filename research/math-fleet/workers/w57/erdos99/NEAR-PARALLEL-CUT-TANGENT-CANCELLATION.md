# Tangent cancellation for coordinated near-parallel pure cuts

2026-12-11 UTC, w57 generation 3. Written mathematical extension of COORDINATED-PURE-CUT-ROTATIONS.md (11e3d19904fedeb15438923c4da725d618d2a767); not independently reviewed or Lean formalized. Uses the same original-coordinate minimal full-cardinality core H, disjoint nontrivial pure cuts, vectors w_e,u_j,v_j, signed entries s_ej and counts r_e. The new projection criterion can be much weaker than the earlier requirement w_e dot(s_ej u_j)>r_e.

## Near-parallel tangent cancellation

Orient the cuts so there is a reference unit tangent v with |v_j-v|<=eta for all j. Let u=-Jv and fix 0<beta<=1. Set N={diameter pairs e: |w_e dot v|<beta D}. Impose the additional scalar equations

    S_N a=0, where (S_N a)_e=sum_j s_ej a_j for e in N.

Assume

    w_e dot(s_ej u_j) > eta^2 r_e / beta^2      for all e and j with s_ej!=0.     (1)

Then the only a satisfying both L a<=0 and S_N a=0 is zero, with L as in COORDINATED-PURE-CUT-ROTATIONS.

Proof: For any e put b_e=sum_j s_ej a_j, E_e=sum_j s_ej a_j (v_j-v), and V_e=b_e v+E_e. By Cauchy-Schwarz,

    |E_e|^2 <= eta^2 r_e sum_{j:s_ej!=0} a_j^2.

If e in N, b_e=0 by the extra equations, so |V_e|=|E_e|. If e not in N and its first-order diameter derivative is zero, then w_e dot V_e=0. In the plane, the absolute u-component of a vector perpendicular to w_e equals its norm times |w_e dot v|/D. Therefore

    beta |V_e| <= |u dot V_e|=|u dot E_e|<=|E_e|.

Combining, every neutral first-order diameter pair obeys

    |V_e|^2 <= (eta^2 r_e / beta^2) sum_{j:s_ej!=0} a_j^2.

For a nonzero a choose epsilon in (0,1) so the strict inequalities (1) survive multiplication of the left sides by (1-epsilon). Use the identical second-order cut displacement from COORDINATED-PURE-CUT-ROTATIONS, namely t a_j v_j-(1-epsilon)t^2 a_j^2 u_j/2. Each touched diameter pair with strict negative first-order coefficient shortens for sufficiently small t independently of its higher-order terms. For a touched neutral diameter pair, the displayed bound and (1) give a strictly negative quadratic coefficient. Untouched pairs do not change. Every contact across a cut with nonzero amplitude strictly lengthens. The same full-cardinality strict-slack and component-translation argument gives a proper smaller original core or strict global diameter decrease. Both contradict minimality or optimality.

Thus on the linear subspace K=ker S_N, the restrictions of the rows of L positively span K (identified with its dual by the Euclidean inner product). If q=rank S_N<r then at least r-q+1 distinct rows with nonzero restriction to K are necessary. If q=r the subspace is zero and that last counting assertion is not made. This is a test using first-order inequalities and extra scalar equations only on almost-axial diameters. The angular separation of original diameter vectors from the previous note bounds the number of those extra rows: since directions are unoriented and separated as ordered pairs, |N|<=floor(2D arcsin beta)+1 for beta<1 (one representative per unoriented direction, using the interval around u; the direction may be reversed to place it there). The inequality with a strict interval boundary is safe with the stated upper bound.

For eta=10/D and r_e<=C D, the projection threshold in (1) is at most 100C/(D beta^2). Choosing beta=D^(-1/3) makes the threshold tend to zero and the number of auxiliary near-axis rows O(D^(2/3)). Consequently, a narrow near-parallel family having a uniform positive projection lower bound is forced to exhibit an almost-full-dimensional positive-spanning obstruction on a subspace of codimension O(D^(2/3)), even if r>=D. No claim is made that all original tracks have positive crossing projections or that the relevant projected row count is too small.

## Exact parallel special case without a size restriction

If every oriented u_j equals u, it is sufficient that all crossing projections w_e dot(s_ej u)>0, with NO upper bound on r or r_e. Indeed a in ker S for the full signed cut matrix S would give V_e=(S a)_e v=0 for every diameter pair. For a nonzero a the same strict second-order contraction on every touched diameter follows from positive projections alone; hence S has column rank r. If b is the number of distinct terminal signatures and h the number of connected components after contracting the diameter graph onto the signatures, incidence factorization gives r<=b-h. This does not require the first note's stronger projection budget. For exact parallel cuts, only diameters exactly parallel to u can require the additional S_N equations: choose beta below the smallest positive |w_e dot v|/D if any such value exists. L then vanishes on those near-axis rows, and the remaining rows restricted to K must positively span K. All these tests concern the actual original diameter graph and do not assume a consistent global lattice labeling.

## Limitations

The estimates are conditional written mathematics, not a verified root proof. They do not establish that near-parallel families of actual exterior-to-exterior tracks have positive crossing projections, nor exclude off-core nonunit matching edges. The useful next obligation is to use the terminal-block geometry and strip deficit to bound the support of the necessary near-parallel tangent rows, or construct explicit amplitudes satisfying the displayed linear constraints.
