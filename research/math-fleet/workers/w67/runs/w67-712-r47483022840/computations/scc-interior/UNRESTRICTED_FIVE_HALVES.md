# One part must have mass greater than five halves

Consider a finite positive support-minimal stationary counterexample to the normalized coefficient-eight square-cover inequality. Then max(A,B)>5/2. The bound applies with no restriction on either support size or number of marks.

Write A≥B and V_A=AΣ_Ap_i(U_i−ū_A)²=A[D_A+(B−1)T_A−W_A]−(T_A−Z_A)². The ordered row identity is H_A=8Q+2V_A. The all-size part of DISTANCE_INTERACTION.md gives the additional lower term 4V_A²/(AB)² independently of the row mean square and of the residual endpoint projection. Since 4v²≥(8/3)v−4/9 for every real v, this term at v=V_A/(AB) changes the earlier row bound by replacing 2V_A with

    [2−8/(3AB)] V_A + 4/9.

The B row has the identical coefficient and constant. Use both residual covariance lower bounds with slopes 3δ/(4w) and 3δ/[4(1−w)] exactly as in UNRESTRICTED_TWELVE_FIFTHS.md. This is permissible because the distance interaction is orthogonal to all additive endpoint regressors. The argument here does not use support-dependent collision corrections, the finite-rank trace term, or any further outgoing-degree projection.

It remains to exclude 12/5<A≤5/2, since the earlier result rules out A≤12/5. The product bound gives B>4/3. Each mass box in the replay has maximal endpoints A,B and minimal endpoints a,b, intersecting with B≤A before taking bounds. The modified coefficient lies between c_lo=2−8/(3ab) and c_hi=2−8/(3AB), both positive. Thus in each A row the constant coefficient of A(B−1)T_A is bounded by c_hi, the subtractive gap-square coefficient by c_lo, the positive D_A coefficient by c_hi A, and the available W_A cost by c_lo a. Add 4/9 once to each row. The opposite row uses the same two c values.

All other interval enclosures, signed-product conventions, exact clipped optimization in d_A,d_B, incoming and outgoing path charges and pooled covariance allowances are those of UNRESTRICTED_TWELVE_FIFTHS.md. The five weights w=1/4,3/8,1/2,5/8,3/4 are tested with (λ,δ)=(3/4,1/2),(1/2,3/8),(1,1/4). The residual shares r, total residual Z and excess share t have their full admissible intervals. A strictly negative upper bound for any tested combination, or a rationally verified empty box, is required at every leaf.

Run `node verify_unrestricted_five_halves.mjs` beside unrestricted_five_halves_trees.json and compare its full output with unrestricted_five_halves_receipt.json. The discovery search uses floating arithmetic to suggest subdivisions and candidate prices, while the proof uses signed exact rational arithmetic on each actual parameter box. The six-slab forest has 493,212 nodes, 246,609 leaves, 5,437 rationally empty boxes and maximum depth 61. This mass bound is a necessary condition for a stationary counterexample and does not close the unrestricted registered theorem.
