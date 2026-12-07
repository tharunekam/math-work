# A part must have mass greater than 7/3

Every finite positive support-minimal stationary counterexample to the normalized coefficient-eight square-cover inequality has max(A,B)>7/3. The all-size threshold 23/10 in ROW_MASS_SQUARE.md gives the starting lower bound.

Write A≥B and combine the two fourth-moment rows of ROW_MASS_SQUARE.md before absorbing W_A,W_B into Young inequalities. Give the A row weight w and the B row weight 1−w. Set

    C_A=2wA+8(1−w)L_B/B,  C_B=8wL_A/A+2(1−w)B.

These are the full linear coefficients of W_A and W_B after expanding both row squares. The shared interpolated upper bound for 8Q contains 6λ(J_A+J_B), λ=16/25. Using J_B²≤(A−1)(D_A−D_A²/Z_A)W_B^+ and the opposite inequality, the positive variance allowance becomes v_A(D_A−D_A²/Z_A)+v_B(D_B−D_B²/Z_B), where

    v_A=9λ²(A−1)/C_B,  v_B=9λ²(B−1)/C_A.

The remaining linear loss from W_A^0,W_B^0 is at least min{C_A/(A−1),C_B/(B−1)}T_A T_B by the earlier excess-pair inequality. Additionally the expansion gives the losses 4(1−w)W_A²/B²+4wW_B²/A². For 0<w<1 their sum is at least

    4(T_A T_B)² / [(A(B−1))²/w+(B(A−1))²/(1−w)].

This follows by weighted Cauchy since (A−1)W_A+(B−1)W_B≥T_A T_B, and the endpoints w=0,1 allow zero. The linear losses and these quadratic losses enter the original expansion separately.

The remaining terms are those of ROW_MASS_SQUARE.md. The program bounds C_A,C_B from below before taking upper bounds on the two variance prices. It maximizes the resulting concave quadratics on the intervals for D_A/Z_A,D_B/Z_B. It tests w=0,1/4,1/2,3/4,1 independently in each rational box in coordinates A,B,Z,Z_A/Z,T_A/T. For unrestricted supports both row multipliers are one.

Run `node verify_pooled_row_mass.mjs` beside pooled_row_mass_trees.json. All 251,538 leaves were checked by signed rational arithmetic, including 5,905 empty leaves, to maximum depth 35. The receipt records the strict minimum gap. The fixed splits are compressed by identifying identical subtrees, and are independently checked on each actual parameter box.
