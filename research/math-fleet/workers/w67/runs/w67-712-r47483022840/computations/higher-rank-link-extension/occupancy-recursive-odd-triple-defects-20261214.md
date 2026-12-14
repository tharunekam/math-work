# Odd-fibre omitted-triple defect envelope

Lower-construction strand only. Keep the shadow-compression clock assumptions and exact score identity of occupancy-recursive-even-triple-defects-20261214.md. Now q=r+3 is odd. Let U,D be uncovered pair count and repeated pair excess, J=U+D. At each vertex the sum of uncovered and excess degrees is even, since q-1 is even and the sum of pair multiplicities at a vertex is twice its marked triple degree. Thus the loopless multigraph of defects (uncovered pairs with weight one, repeated pairs with weight d_e-1) has even degrees. J=1 is impossible; J=2 requires two parallel excess edges, so U=0,D=2, one pair has multiplicity three and all other pairs multiplicity one. In this case W=0, P-D=1, L=b3+4b4=0: no link can have a triangle, which would require three distinct incident repeated pairs. J=3 requires a simple triangle of defects. Also 3m=choose(q,2)-U+D.

For arbitrary J let W,T_U denote uncovered graph wedges and triangles, P=sum_e choose(d_e,2), L=b3+4b4=sum of link triangle counts. The following caps hold:
  W <= min(choose(U,2),(q-2)U);
  P-D <= min(choose(D,2), floor((q-4)D/2));
  L <= min(choose(D,3), floor((q-2)D/3)), b4 <= floor(L/4).
For the second, x=(d_e-1)_+ <= q-3 and choose(x,2) <= (q-4)x/2, and superadditivity gives the other cap. For the third, each link triangle gives a triple of distinct repeated pairs through its center, an injective encoding into three-element subsets of the repeated pair support (size <= D). Alternatively a link triangle uses three wedges; its wedges are sum_{e incident v} choose(d_e,2) <= (q-2)e_v/2, where e_v is excess degree. Sum over v and divide by three.

Use X,Y,A2,A3,a2,a3,a4,R as in the earlier exact score:
 S=K-XU-YD+A2 W-A3 T_U+R[a2(P-D)+a3 L+a4 b4].
All finite difference coefficients here are nonnegative. For caps w,p,l above,
 K-S >= XU+YD-A2 w-R[a2 p+a3 l+a4 floor(l/4)].
Independently the pair-normalized chord with K2=a2+(2/3)a3+(1/6)a4 implies
 K-S >= XU+YD-A2 w-R[K2 p+(K2-a2)D].
Take the maximum of these two lower bounds on loss. The candidate with J=2 has exact loss 2Y-R a2.

At q=11 (r=8), choose(q,2)=55, excluding J=0 by divisibility. A binary feasibility search produced the explicit 19-triple family in the replay; the replay verifies all pair multiplicities without trusting the solver. Its four-set histogram is (181,146,3,0,0), so it has exactly the J=2 score. All 8,762 integer pairs (m,U) with D>=0 and J>2 are strictly worse under the maximum loss bound, at both the original and final rates (the integer relaxation may include infeasible pairs). At the original rates the density floor is 60749920325521540130599410694216215125212228710275/10^50. At the refined rates it is 60805819814457435653860657867678637309753506422328/10^50, strictly above the previous graph upper floor 60781123691629910332664045496183391397599273751114/10^50. The final rates were selected by three exact rational coordinate sweeps (228 trials, 36 accepted strict improvements). No global clock-rate claim, unrestricted Turan upper bound, full-catalogue claim or root solution. This closes the omitted-triple family at both pinned rate tuples. No native Lean credit for this theorem.
