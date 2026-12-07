# Forced rectangles for a dominant atom

Use the stationary K=8 framework of HEAVY_ATOM_CODES.md. Let x,y be arbitrary B atom masses with y>3/4, xy>3Z_B/4 and x+y>1. Put X,Y for their sets of marked A predecessors. These are disjoint by marked row capacity. Every a in X and b in Y makes an alternating square with x,y. The two potential A middles both exceed their marginal. The B middle y exceeds the 3(U_a+U_b)<=6 pair-Hessian budget. Consequently the selected face {a,b,x} is forced for the entire rectangle X times Y, and 8x<=3(2-r_a-r_b).

Let P_X,P_Y be the group masses. If P_X>0 let R_X be the mean residual on X, and R_Y the maximum residual on Y. The forced faces cost P_X P_Y at x, while I_x=P_X R_X. Stationarity gives P_Y<=3R_X/4. Average the Hessian bound on X at a maximizing b to get R_X+R_Y<=2-8x/3. Thus

    I_y <= P_Y R_Y <= (3/16)(2-8x/3)^2.

When x+y>27/16, x>11/16 and y>27/32 provided x<=y. In that case R_X+R_Y<1/6, P_Y<1/8, I_y<1/192, g_y<1/256, and r_y^2<1/96. Both atoms are marked by the 6/11 obstruction. Every marked A outside Y receives from y, so total marked A mass is less than 9/8. If instead P_X=0 in a closure, stationarity forces I_x=r_x=0. The three-mark finite certificate handles this branch directly.

For fixed y>3/4, take the family H of every other B atom x satisfying xy>3Z_B/4 and x+y>1. For each b in Y the rectangles for distinct x contribute distinct faces to g_b, giving

    sum_(x in H) x P_X <= g_b <= 3(Z_B-y r_y)/4 - 3r_b^2/8.

This is valid even if different x have overlapping predecessor sets. In particular any atom x>1/(4y) belongs to H, since y>3/4 and Z_B<1/3. The bounds apply to arbitrary numbers of marked vertices.

If a dominant y>3/4 has a rival x>1/2 whose owner group has positive mass, the same rectangle gives P_Y<=3(1-x)/4<3/8, since every owner in X sends to x. Thus no marked A atom of mass at least 3/8 can send to y. In particular, when A has at least three and B at least two atoms above one half, the marked heavy B atom must have mass at most 3/4 provided the unmarked B atom's owner group has positive mass. HEAVY_ATOM_CODES.md shows that one marked heavy A would otherwise send to it.
