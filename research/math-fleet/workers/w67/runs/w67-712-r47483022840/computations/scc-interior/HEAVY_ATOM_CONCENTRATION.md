# Concentration of the owners of heavy atoms

Use the normalized K=8 generic stationary setting of HEAVY_ATOM_CODES.md. Let H be any finite family of at least two B vertices b_i with masses s_i>1/2. They need not all be marked. Let X_i be all marked A vertices sending to b_i, P_i their total mass, T_i their first residual moment, and r_i the residual of b_i. Write P=sum P_i, Pmax=max P_i, W=P-Pmax and

    S = sum_(i<j) P_i P_j,
    V = sum_(i<j) P_i P_j min(s_i,s_j),
    D = sum_i r_i^2.

The following division-free inequality holds:

    (8 S + 3 D) W + 16 V <= 12 S.

When S>0 it gives W(1+3D/(8S)) <= 3/2-2V/S. In particular, all owner groups except the largest have COMBINED mass at most 3/2-2 min_i s_i. For heavy atoms greater than 3/5 their combined mass is less than 3/10. The number of atoms and the number of marked vertices on either side are unrestricted.

Since every marked A row has capacity one, the X_i are mutually disjoint. For a in X_i and b in X_j, i!=j, the four vertices form an alternating square. Either possible A middle costs s_i s_j>1/4, above its stationary marginal. At least one face {a,b,b_i} or {a,b,b_j} is selected. It contributes p_a p_b to the payer's marginal. Across unordered i,j and all a,b the two-face sets are disjoint: the A endpoints determine their disjoint owner groups. Summing, S<=sum_i g_{b_i}. The stationary identity gives 8 sum_i g_{b_i}=6 sum_i T_i-3D because I_{b_i}=T_i. Hence 8S+3D<=6 sum_i T_i.

The same square has selected B-middle mass at least min(s_i,s_j). The distinguishing marked B mass is at most U_a+U_b=2-r_a-r_b, so r_a+r_b<=2-8min(s_i,s_j)/3. Multiply by p_a p_b and sum over its entire cross product; then sum over unordered i,j. This gives

    sum_i (P-P_i) T_i <= 2S-(8/3)V.

Every T_i is nonnegative and P-P_i>=W. Multiply the marginal inequality by W and combine with this last bound to get the displayed result. If S=0 there is at most one positive P_i so W=0 and V=0. This covers zero group masses in the generic closure. Even in this degenerate case the standing square-Hessian bound rules out two atoms above 3/4, so the coarser 3/2-2 min(s_i) upper bound is nonnegative.

The argument also works for a family with pairwise s_i+s_j>1 and s_i s_j>3Z_B/4, where Z_B is the B first residual moment. The strict 1/2 threshold is a convenient uniform statement. For nested heavy thresholds the conclusion can be applied at each level, each time removing only the largest remaining owner group.

## Opposite marked mass

Write Astar for the total marked A mass. For any marked b_i in H, all marked A outside X_i receive from b_i, so Astar-P_i<=U_i=1-r_i. Remove one index i0 attaining Pmax and let J be the remaining marked indices of H. Then

    |J| (Astar-1) + sum_(i in J) r_i <= W <= 3/2 - 2 min_i s_i.

In particular if m>=2 marked B atoms exceed a common threshold s>1/2, their opposite marked mass is at most 1+(3/2-2s)/(m-1). At exactly three B marks, HEAVY_ATOM_CODES.md gives at least one marked mass <=1/2; TWO_HEAVY_THREE_MARKED.md bounds the other pair by 8/5. Their total is at most 21/10. Since A<=21/10 and one part exceeds 11/5, B has unmarked mass greater than 1/10.

The same proof applies on a graph of expensive pairs when the marked predecessor groups are pairwise disjoint for any reason. Take any edges ij for which s_i s_j>3 Z_B/4, restrict S,V to these edges, and replace W by the minimum over i of sum_(j adjacent i) P_j. The rectangle costs remain distinct, and the Hessian summation now has coefficient sum_(j adjacent i) P_j at T_i. This gives the same division-free inequality. The complete heavy graph specializes to W=P-Pmax.
