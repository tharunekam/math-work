# Retaining both row inequalities forces a part above 23/10

Every finite positive support-minimal stationary counterexample to the coefficient-eight square-cover inequality at threshold one has max(A,B)>23/10. When min(A,B)≤21/10 the larger part exceeds 7/3. These improve the mass bounds in REPRICED_MASS_SQUARE.md. We use its max(A,B)>20/9 as the starting lower bound. The result applies to arbitrary finite supports. The special case with exactly three generic marks on B has B>7/3 because its opposite part is at most 21/10.

Use the definitions of FOURTH_MOMENT.md, OVERFLOW_RESOURCE.md and MASS_SQUARE_ELEVEN_FIFTHS.md. Write A≥B, Z=Z_A+Z_B, D=D_A+D_B, T_A+T_B=T=(A−1)(B−1)−1+Z. Let λ=16/25, c=λ+(1−λ)A. Both T_i are nonnegative. The first moment Z is positive and at most 1/2. The earlier part inequalities give Z/3≤Z_i≤2Z/3, 3D_A≤4Z_A−2Z_B and its reverse. Weighted Cauchy gives D_A≥Z_A²/A and D_B≥Z_B²/B. All residuals lie in [0,1], hence D_i≤Z_i.

## A separate necessary bound for each row

Define L_A=1−Z+[(A−1)Z_A+T_A+Z_B−D_B]/A. Use L_B with the sides interchanged. The A-row fourth moment gives 4(L_A+W_B/A)²+2(T_A−Z_A)²≤8Q+2A[D_A+(B−1)T_A−W_A]. Use 8Q≤c(2Z−3D)+6λ(J_A+J_B), expand the square and discard its nonnegative quadratic term in W_B. In J_A²≤(B−1)(D_B−D_B²/Z_B)W_A^+, absorb 6λJ_A using the cost 2A W_A^+. In the opposite-side inequality for J_B, use the cost 8L_A W_B^+/A. For the remaining inactive-source mass use (A−1)W_A^0+(B−1)W_B^0≥T_AT_B. It follows that

    0 ≤ c(2Z−3D)+2A[D_A+(B−1)T_A]−4L_A²−2(T_A−Z_A)²
        +u_A(D_A−D_A²/Z_A)+v_A(D_B−D_B²/Z_B)−η_A T_A T_B,
    u_A=9λ²(A−1)A/(8L_A),  v_A=9λ²(B−1)/(2A),
    η_A=min{2A/(A−1),8L_A/[A(B−1)]}.

The B-row gives the same inequality with the two sides interchanged and the same c. For any 0≤w≤1, w times the A-row upper bound plus (1−w) times the B-row upper bound must be nonnegative.

## Five-dimensional rational calculation

The subdivision coordinates are A,B,Z,r=Z_A/Z and t=T_A/T. When T=0 use t=0. We test r∈[1/3,2/3], t∈[0,1], and 0≤Z≤1/2, relaxing to include Z=0. In each tested domain A runs from 20/9 to an upper bound Amax. Since T≥0, B must be at least 1+1/[2(Amax−1)].

Write d_A=D_A/Z_A and d_B=D_B/Z_B. The bounds above imply Z_A/A≤d_A≤min{1,2−2/(3r)} and the analogous B interval with r replaced by 1−r. Define L_A0=1−Z+[(A−1)Z_A+T_A+Z_B]/A, so L_A=L_A0−Z_B d_B/A. Give u_A,v_A upper bounds and η_A a lower bound on the box before expanding. The row bound becomes the constant

    2Zc+2A(B−1)T_A−4L_A0²−2(T_A−Z_A)²−η_A T_AT_B

plus the two separated terms

    Z_A[(2A−3c+u_A)d_A−u_A d_A²],
    Z_B[(−3c+v_A+8L_A0/A)d_B−(v_A+4Z_B/A²)d_B²].

The code takes outward rational bounds for every monotone term. It combines the two row bounds using each of w=0,1/4,1/2,3/4,1 before maximizing each one-variable concave quadratic at its clipped rational vertex. A negative upper bound for any of the five combinations excludes the entire box. Negative maxima are multiplied by the lower endpoint for Z_i. Empty boxes use only B>A, T<0 or incompatible d_i bounds.

Run `node verify_row_mass_square.mjs` beside row_mass_square_trees.json. The subtree dictionary reconstructs complete binary subdivisions; every node is visited with its own rational box. The small unrestricted 9/4 check uses 11,899 leaves. The stronger unrestricted 23/10 check uses 214,810 leaves, depth 36. The conditional 7/3 check uses 10,061 leaves. The receipt records the exact strict minimum rational gap for every domain. The covering trees were discovered numerically; the replay uses only exact rational arithmetic for its mathematical comparisons.
