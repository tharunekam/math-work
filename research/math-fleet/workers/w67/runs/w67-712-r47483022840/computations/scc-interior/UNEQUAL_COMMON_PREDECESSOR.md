# The common predecessor of the unequal heavy pair

Retain the only remaining three-mark pair x,y>6/11: x<=3/5, y>=5x/3>10/11, third B mark c<=1/2. Write X for A signatures 2 and 6, Y for 1 and 5, and w for mass of the unique possible A signature 4 (zero if absent). The total exclusive masses P_X,P_Y include unmarked A. As in UNEQUAL_UNMARKED_PROJECTION.md, P_X>0, P_Y<=15/44, and r_y<1/4. The B signatures give the exact identities

    P_Y = P_X-r_x+r_y,
    A-w = 1-r_y+P_Y.

Here both x,y are marks, so U_x=1-r_x, U_y=1-r_y. The only A vertices sending to both are precisely signature 4.

If signature 1 occurs, its only incoming marked B vertex is x. The forced rectangle in UNEQUAL_ALL_MARKED.md costs x P_X at this vertex. Its stationary marginal is at most 3x r_x/4, hence P_X<=3r_x/4. In particular r_x>0 and P_Y+r_x/4<=r_y. Put t=1-y. Since r_y^2<=2tP_Y, completing the square gives r_x,r_y<=2t<2/11 (use (P_Y+r_x/4)^2>=P_Y r_x, including P_Y=0 separately). Also A-w<=1-r_x/4<1, forcing a positive w. Every unmarked B must send to w or its outgoing mass would be below one. Thus U_w=x+y<=8/5.

If signature 2 occurs, its only incoming marked B vertex is y, and the forced rectangle gives xP_Y<=3yr_y/4. Since y/x<11/6, this gives A-w<=1+(3/8)r_y<35/32. The lower bound A>1+11/[18(k-1)]>=101/90 for k<=6 implies w>41/1440. If neither signature 1 nor 2 occurs then all four necessary marks are 3,5,6,7. Removing the possible zero-mass label 4 would give the already excluded all-marked numerical instance. Hence every surviving unequal pair requires an A vertex sending to both x,y.

## The bound when signature 1 is marked

In this case c<=1-y=t, because this marked A vertex sends to both. The inequalities above give

    t r_x <= 4t r_y-2r_y^2,
    x r_x+y r_y <= t (4x+y)^2/(8x)
                  = t (2x+y+y^2/(8x)) <= 583 t/240.

For the second display complete the square in r_y; t=0 would force r_y=0 and P_X=0, already excluded. The last bound uses x<=3/5, y<=1, x>6/11.

Suppose w>=6/11. Since c points to w, r_c<=1-w<=5/11. Hence

    Z_B <= (583/240+5/11)/11 = 7613/29040 < 32/121.

It follows that every A residual is less than 8/11. Take any unmarked B vertex d. We already know d points to w. Every A predecessor a of d differs from w and receives from some b in {x,y}. Consider the alternating square d -> w -> b -> a -> d. Both possible faces containing w and b are unaffordable: their product exceeds 1/4, so the marginal at the third vertex is too small. Each remaining face costs at least min(w,b) p_a >= (6/11) p_a at d. Different a give distinct faces. If the total incoming A mass at d were positive, this would contradict g_d=3 I_d/4, since every one of its contributors has residual strictly less than 8/11.

Thus every unmarked d receives zero positive A mass and has g_d=0. Delete all unmarked B. No positive A outgoing mass or deficit changes; the deleted B deficits were zero. All deleted face products were zero as well. The retained total mass is at least A>1, so a violation would persist on a graph with only x,y,c in B. The direct K=6 certificate for supports at most three on one side is computations/multipartite-scc/three-by-many/UNIVERSAL.md, Git 0cec95443d7ed94f9c3c00ae9b2534fe5256616c. To apply its strongly connected statement to a general graph, remove sink components one by one: at a component with total already removed mass S, old outgoing mass is at most its internal outgoing mass plus S, so the component inequality at 1-S telescopes. Singleton components satisfy the scalar cubic increment. Alternatively the deletion directly contradicts support minimality, since B>11/5 and x+y+c<=21/10 ensure there was a positive unmarked B vertex.

Consequently w<6/11 and A<17/11 when signature 1 is marked. The stationary maximum outgoing mass exceeds 27/16, so it cannot occur on B or on the unmarked w. Every such hypothetical configuration has a second unmarked A signature bearing this large outgoing row.
