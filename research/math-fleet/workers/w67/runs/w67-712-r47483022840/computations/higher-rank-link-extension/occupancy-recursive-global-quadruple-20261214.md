# All-rank uncovered-shadow loss and global nine-fibre quadruple optimum

Independent repeated-fibre lower strand. Root Erdos712.erdos_712 IN_PROGRESS. No foreground upper-bound work.

## All-rank two-term loss inequality

Retain the omitted-set shadow compression notation q=r+t, H simple t-uniform, m blocks, U uncovered (t-1)-faces, D=sum(d_F-1)_+, Q=sum binom((d_F-1)_+,2). For each unmarked t-set B let u_B be its number of uncovered faces. Every uncovered face has exactly r+1 extensions, all unmarked. Thus sum u_B=(r+1)U. Two distinct uncovered faces can be together in at most one t-set, giving sum binom(u_B,2)<=binom(U,2). The distinct-child survival integral f_j has integrand C(x)y(x)^(t-j), C>=0, 0<=y<=1. Convexity gives f_t-f_(t-u)>=(u/t)(f_t-f_0). Also the elementary second Bonferroni bound 1-y^u>=u(1-y)-binom(u,2)(1-y)^2 holds (e.g. union of u independent events). Integrating and summing gives
loss >= max{ (r+1)U(f_t-f_0)/t, (r+1)U(f_t-f_(t-1))-binom(U,2)(f_t-2f_(t-1)+f_(t-2)) }.
The last coefficient is nonnegative. This applies to every H, complete or incomplete, and every positive rate tuple. It strengthens the chord for small U.

## All-rank mixed overlap cap (odd r, t>=3)

For B of size t-2 the local signed defect D_B-U_B = 2m_B-(r+2) is odd; x_B=D_B+U_B is positive odd. Each e_F=(d_F-1)_+<=r. The capped convex sum Q_B<=c_r(D_B)<=c_r(x_B), where c_r(x)=floor(x/r)binom(r,2)+binom(x mod r,2). For 1<=x<=r this is <=r(x-1)/2; for x>=r use c_r(x)<=(r-1)x/2<=r(x-1)/2. Summing local identities yields
Q <= floor[r*((t-1)(D+U)-binom(q,t-2))/(2*(t-1))].
Also Q<=(r-1)D/2 and U+D>=binom(q,t-2)/(t-1). This extends the preceding full-cover cap to incomplete shadows. The parent pair moment P=D+Q exactly. With B=g_1-g_0 and K=(g_(t+1)-g_0-(t+1)B)/binom(t+1,2), the earlier positive binomial chord gives the normalized score envelope
S <= (binom(q,t)-m) f_t - loss + (r-1)/2 * [binom(q,t+1)g_0 + rm B + (D+Qcap)K].
Here loss is the maximum of the two lower bounds above; K>=0. This is a constructive-family optimization bound, not an unrestricted density upper bound.

## Strict cap for the 26-block complete shadow at q=9,t=4

D=20, sum over 36 pairs D_B=60, Q<=20 by the mixed cap. If Q=20, equality at every pair is necessary. In the scalar cap c_5(x)<=5(x-1)/2, equality occurs only at x=1,5: for 1<x<5 strict by x(x-1)<5(x-1), and for x>5 strict by 2x<5(x-1)/2. Thus exactly six pairs have D_B=5 and thirty have D_B=1. At a point v with k_v incident high pairs, 2D_v=8+4k_v, so D_v=4+2k_v. Since D_v=3m_v-28, D_v≡2 mod 3, hence k_v≡2 mod 3 and k_v>=2. The nine points require at least 18 high-pair endpoints, but six pairs give only 12. Contradiction; Q<=19.

## Global pinned-rate optimum

Use the preceding minimum-cover rigidity/moment witness of 25 blocks, with b=(12,107,4,2,1,0), which maximizes the score among (m,U)=(25,0) for every positive rate tuple. For all other H the constraints 0<=m<=126, max(0,84-4m)<=U<=84, D=4m-84+U, D<=5(84-U), U+D>=12 are necessary. If U=0, m>=25 follows from D_v>=5 (eight incident odd pair excesses, D_v≡2 mod 3) and sum_v D_v=3D. For (26,0) use Q<=19. The exact Fraction replay compares every one of the 4475 remaining relaxed integer states with the witness, using the preceding all-rank envelope. All comparisons are strict at rates (371,63000,194040,158760,17280000), worst gap -0.0126183883696 in the normalized score (m=26,U=0). Thus the witness maximizes over ALL 2^126 omitted-quadruple families at these rates, not just minimum covers.

Three deterministic coordinate sweeps (165 trials, 9 accepted) improve the rates to (5,66150,203742,166698,1105920000). The same 4475 strict comparisons pass, worst gap -0.0133139983635. The old floor 53957180245841628383050917488947136207875711167695/10^50 is reproduced; new floor 53998144036803921451648960890538485325703798018465/10^50. All numerical assertions use exact Fraction arithmetic, displayed decimals for orientation only. The new floor is below Sidorenko 369/625; no global rate or unrestricted density optimum. No new kernel credit for the combinatorial theorem.
