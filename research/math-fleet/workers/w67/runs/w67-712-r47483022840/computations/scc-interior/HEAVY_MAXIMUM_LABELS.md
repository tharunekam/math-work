# Excluding labels 1 and 2 as the maximum outgoing row

Retain COMMON_SOURCE_HALF.md: x≤6/11, y>5/6, t=1−y<1/6, c≤1/2, w> A−1>11/83 (k_A≤6), w<x, and every B vertex d outside x,y sends to w. Use X,Y for the full exclusive A owner masses for x,y. Their crossed squares force {a,b,x} for a∈X,b∈Y. The y middle in fact cannot occur on **any** A pair since 8y>3(x+y+c), an upper bound for its pair-Hessian budget on all A. The common rectangle uses disjoint faces from the new charges below.

## A label 1 row

For v=1 its remaining marginal after the old charge is g_v−xX≤x(t/2−r_x/4): this follows from Y=X−r_x+r_y, r_y²≤2tY, (r_y−t)²≥0 and g_v≤3xr_x/4. Thus the face {w,x,v} is unaffordable at v since w>t/2. Each target d other than y sends to w. The square v→d→w→x→v must pay either wp_d at x (face {w,x,d}), or at least wp_d at v. Include d=c in this sum, because c→w. At x the old charge XY already applies and g_x−XY≤9(1−x)r_x/16 because X≤3r_x/4. With r_x≤2t, adding the two remaining budgets gives

    w(U_v−y) ≤ 9(1−x)t/8 ≤ 9t/16.

For 0≤t≤1/6 one has (11/83)(11/16+t)>9t/16. Hence U_v<27/16.

## A label 2 row

Here g_v≤3y r_y/4, and its old charge is xY. All its outgoing targets other than x, including c, send to w. For each target d use v→d→w→y→v. The face {w,y,v} is unavailable by the global y-middle prohibition. Thus w(U_v−x)≤g_v−xY+g_y. Since g_y≤3tY/4 and r_y²≤2tY, completing the square gives

    w(U_v−x) ≤ (3/4)y r_y − (x−3t/4)Y
               ≤ 9y²t/[32(x−3t/4)] ≤ 3t/4 ≤ 1/8.

The coarse endpoint estimates use x≥1/2, t≤1/6 and y≤1. Therefore U_v<6/11+83/88<27/16. More generally a row v receiving y has w·mass{d:v→d→w}≤g_v+g_y, with any previously forced, disjoint costs subtracted from the applicable marginals.

## A label 5 maximum must select its common return face

If v=5 is unmarked, then the y owner of label 1 is marked (by domination and the fact that w sends to both). That owner sends to y,c. The only marked A vertex sending to y is now label 1. Consequently c≤t, and r_y²≤2(t−c)Y. In fact t−c>0: otherwise r_y=0 and Y≤r_y−r_x/4 forces X=0, contrary to its marked ownership. All the previous label-1 residual estimates remain true with t'=t−c in place of t, so r_x≤2t'. The marginal at v=5 is bounded by 3(xr_x+c r_c)/4. If the face {w,x,v} were absent, the same counting at v and x would give

    w(U_v−y) ≤ 9(1−x)t'/8 + 3c r_c/4.

Since c→w and w>11/83, r_c≤1−w<72/83. The right side is at most (54/83)t. On the left a hypothetical U_v>27/16 gives more than (11/83)(11/16+t), exceeding (54/83)t for t≤1/6 (the difference is at least 19/3984). Hence if v=5 supplies the compulsory maximum, {w,x,v} must actually be selected. This consumes its separate three marginal budgets on top of the prior x-rectangle faces.

These arguments apply to the real stationary-limit weights. The scalar Lean helper CommonSourceHalf.lean includes elementary end estimates; complete finite combinatorial assembly is not yet kernel-certified.
