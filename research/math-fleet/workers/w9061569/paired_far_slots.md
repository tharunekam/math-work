# Paired far-neighborhood slots and mixed-wedge debit (G26)

Scope: Erdős 552(ii), actual regular or irregular C4-free graphs. Extends W103's rounded cut and G26's far-neighborhood shifted slots. It is not a universal forbidden-order result.

## Exact finite graph inequality

Use original adjacency A, leave L (distinct vertices with zero common neighbors), B=A entrywise L (original edges not in a triangle), C=A-B, F=L-B. Set g_v=degree, d=min g, r_v=g_v-d, b_v=degree in B, f_v=degree in F, s_v=(Fr)_v, m_v=N-1-g_v, T_v=(L^3)_{vv}, h_v=e_L(N_C(v),N_F(v)).
For any integer k define the preceding shifted-slot right side
  R_v(k)=f_v²+(2k+1-2kd+2r_v)f_v-2(k+1)s_v+k(k+1)m_v.
On the retained ordered pairs uv (u != v, A_uv=0), put
  Z_uv=(AF)_uv-F_uv-k_v.
The far-neighborhood rounding identity proved at e717bb3 gives
  R_v(k_v)-T_v-2h_v=sum_{u retained} Z_uv(Z_uv-1).
Replacing k_v by k_v-1 gives the corresponding sum Z_uv(Z_uv+1). Averaging the two identities gives exactly sum Z_uv².

Choose a common integer K and k_v=K-r_v. The irregular commutator is
  (AL-LA)_uv=(g_u-g_v)(1-A_uv).
Consequently on retained pairs
  Z_uv-Z_vu=(BA-AB)_uv.
Indeed AF-FA=AL-LA+BA-AB and k_u-k_v=-(g_u-g_v). If uv has no common neighbor, the difference is zero. If it has its unique common neighbor w, it is B_uw-B_wv. Thus it equals +/-1 precisely when the two incident original edges at w are respectively triangle-free and triangle-covered. Such mixed wedges have nonadjacent endpoints (otherwise both edges lie in a triangle), and their endpoint pairs are distinct by C4-freeness. Their count is
  W=sum_w b_w(g_w-b_w).
Each unordered retained pair contributes Z_uv²+Z_vu²>=1 if its difference is +/-1 (integers); all other contributions are nonnegative. Therefore the exact finite theorem is
  sum_v (T_v+2h_v) + W
    <= (1/2)sum_v [R_v(K-r_v)+R_v(K-r_v-1)]       (P).
No regularity, divisibility, or asymptotic approximation is used. The complete deficit after subtracting W is the sum of nonnegative pair deficits; equality requires Z_uv=Z_vu=0 on all same-type or zero-common-neighbor retained pairs, and one coordinate zero and the other +/-1 on each mixed wedge. This is additional two-column information, not merely a repeated one-column rounding.

## Fixed-offset theorem

Use N=(d+j)^2+floor((d+j)/2)+eta, j fixed nonnegative, eta=0,1. Let beta=2j+3/2, alpha=lim mean r_v, tau=lim mean b_v/d, kappa=lim tr L³/(Nd²); work on any subsequence on which these limits exist. The standard row-count identity and centered adjacency estimate used in e717bb3 imply r_v=O_j(1), ell_v=O_j(d), and mean |ell_v/d-(beta-r_v-alpha)|²=o(1). For completeness, A²=J+diag(g-1)-L and max row sum of L is O_j(d), so ||Ax||²<=O_j(d)||x||² on x perpendicular to 1. Apply this to r-alpha_d 1 and use the exact leave row identity. Clip b_v/d to t_v in [0,1], error O_j(1/d). Write K=floor(beta-alpha), a=frac(beta-alpha), M=max(a,1-a), and z_v=a-t_v. Hence f_v/d=K-r_v+z_v+o(1) in mean square.

For bounded integer k, R_v(k)/d²=(f_v/d-k)^2+k+O_j(1/d) uniformly. In particular k=K-r_v gives K-r_v+z_v² and k-1 gives K-r_v+z_v²+2z_v, up to mean o(1). The previous independent column rounding lets us take their minimum, yielding
  kappa <= K-alpha + lim mean(z_v²+z_v-|z_v|).
New inequality (P), dropping nonnegative h, and W/(Nd²)=mean t_v(1-t_v)+o(1), instead gives
  kappa <= K-alpha + lim mean(z_v²+z_v-t_v(1-t_v)).
These statements can use a further subsequence for the bounded scalar moments.

Multiply the first by 2M, the second by 1-M and sum. The pointwise algebraic identity (with arbitrary real H) is
  2M[H+z²+z-|z|]+(1-M)[H+z²+z-t(1-t)]
    =(1+M)(H+a-t)-(1-M)[a²+(1-2a)t]+2[z²-M|z|].
Since |a-t|<=M, the last term is nonpositive. Both weights nonnegative, and 1+M>0. Thus
  kappa <= beta-2alpha-tau - ((1-M)/(1+M)) [a²+(1-2a)tau].   (Q)
All quantities are valid for actual irregular as well as regular graphs, at every fixed offset. The extra debit is nonnegative since the bracket interpolates a² and (1-a)² on 0<=tau<=1. It is strictly positive at every interior a. The old fractional envelope may still be stronger away from tau=a; retain the minimum. At tau=a the old envelope cap is K-alpha, whereas (Q) improves it by ((1-M)/(1+M))*a(1-a). This avoids any extra homogeneous-incidence hypothesis.

For regular nearest bands alpha=0, beta=3/2, a=M=1/2:
  kappa+tau <= 17/12.
In combination with the previous fractional envelope and mixing debit this is strictly stronger for 1/3<tau<2/3 (old mixing debit vanishes there). At tau=1/2 the old cap is 1, new cap 11/12. The exact scalar profile tau=1/2, kappa=19/20 is separated; it is not a graph and is not claimed to pass every historical test. The general bound does not prove universal forbidden orders.

## Replays

Python integer matrix/rational audit executed twice with byte-identical output: 167 actual C4-free controls (114 irregular), 65068 unordered graph-pair checks, 2406 mixed wedges, 74 graphs with positive mixed wedges, 1634 paired global ledgers, 803 positive debits, 43 exact square equalities, 40401 rational convex checks, 201 nearest-band scalar checks. The audit reuses the projective-plane/expanded-Petersen generators from the previous audit (overlapping graph sample). Twelve small near-band executions including repeats, no large witnesses. Positive equality control atlas-15 (N=4,d=1,K=0,W=2), not a large witness. No finite example in this sample strictly improves the sum of independently optimized prior local caps; strict separation above is mathematical at limiting scalar-profile level.
Local attachment source SHA256 f71c241a8e8f5a08acfb0a0bd87006d703879dac73be3801bbbf770f82750f45; output SHA256 73f4308875a5f5bd5a713d41be6849913032d184bb3873d738611bd8bcff60. Both replayed locally, not claimed remote archival of those bytes. Auxiliary Lean formalizes integer average, signed difference, pair-sum debit and real-domain interpolation; graph extraction and asymptotic transfer are mathematical. Exact root remains open.
