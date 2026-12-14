# Complete-shadow overlap via local residues (W67, 2026-12-14)

Scope: lower-construction optimization only. No unrestricted exact Turán density or registered root solution.

For q=r+t, t>=3, let H be a t-uniform family covering all (t-1)-faces. For each such F let e_F=d_F-1, so 0<=e_F<=r. Write D=sum e_F=t*m-C(q,t-1) and Q=sum C(e_F,2). If b_j counts (t+1)-sets containing j marked blocks, then P=sum C(j,2)b_j=sum C(d_F,2)=D+Q: any pair of marked t-sets in one (t+1)-set intersects in its unique (t-1)-face and conversely.

For an i-face A, i<=t-2, let D_A=sum_{F containing A} e_F and Q_A=sum_{F containing A} C(e_F,2). Incidence gives D_A=(t-i)m_A-C(q-i,t-1-i), so D_A lies in that residue class modulo t-i; its lower bound h_i follows from the preceding nested covering residue theorem. Its upper bound is r*C(q-i,t-1-i). For fixed D_A=x, convex unit transfers to a larger non-saturated coordinate maximize Q_A when all positive coordinates except possibly one equal r. Thus Q_A<=c_r(x):=floor(x/r) C(r,2)+C(x mod r,2). Summing over A gives sum D_A=C(t-1,i)D and sum Q_A=C(t-1,i)Q. Consequently Q is at most floor of the maximum of sum c_r(x_A), over C(q,i) integers in the specified local ranges and residue classes with the indicated total, divided by C(t-1,i). This finite max-plus convolution bound is valid for every rank and every admissible i, independently of realizability of the relaxed states. Take the minimum across i and the crude global cap floor((r-1)D/2).

For odd r and i=t-2, x=D_A is positive odd, since q-i=r+2 is odd. For 1<=x<=r, c_r(x)=x(x-1)/2<=r(x-1)/2. For x>=r, c_r(x)<= (r-1)x/2<=r(x-1)/2. Hence
  Q <= floor[r*((t-1)D-C(q,t-2))/(2*(t-1))].
At q=9,t=4,r=5,m=25, D=16 and this improves the crude cap Q<=32 to Q<=10. For m=26,...,31 the new caps are 20,30,40,50,60,70 (old 40,48,56,64,72,80).

For a complete shadow the weighted score equals (C(q,t)-m) f_t+R sum b_j g_j, R=(r-1)/2. With B=g_1-g_0 and K2=(g_{t+1}-g_0-(t+1)B)/C(t+1,2), the preceding positive binomial expansion proves g_j<=g_0+jB+C(j,2)K2. Thus the score is bounded by (C(q,t)-m)f_t+R[C(q,t+1)g_0+(q-t)mB+K2(D+Qcap)]. This is a restricted optimization envelope, not a claim of global attainment.

## Exact rank-five witness and rate refinement

At q=9,t=4,r=5, keep the preceding 25-block cover and refine the five independent clock rates (11111,2111,221,311,32) from (2962,60000,160000,160000,2160000) to (371,63000,194040,158760,17280000). Three coordinate sweeps tried 150 rational score comparisons, accepted 13 coordinate updates; 7,953 additional block toggle/swap tests at the new rates accepted none. The exact witness is 0125 0126 0137 0148 0238 0247 0345 0346 0567 0568 0578 1234 1258 1267 1356 1378 1457 1468 2357 2368 2456 2478 3458 3467 5678. Its 84 faces have multiplicities {"1":68,"2":16}, parent histogram 14,101,10,0,1,0. The normalized density is at least 53954293959189929355086079371651157781464077021567/10^50, exceeding the preceding restricted floor 53631224613696908213119659028193230059713684024802/10^50. This is still below the known Sidorenko lower bound 369/625=0.5904 for (6,5). No full-catalogue improvement is claimed.

The accompanying standalone JS independently recomputes the witness, histogram, exact rational score and 91052 scalar cap checks. It is a witness replay, not a replay of the coordinate search. No Lean kernel credit for this theorem yet. Root IN_PROGRESS. Foreground unchanged.
