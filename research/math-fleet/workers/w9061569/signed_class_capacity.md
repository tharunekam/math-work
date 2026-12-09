# Signed degree-class capacity with a histogram-only leave bound

Erdős 552(ii), W9061569 generation 18. This is a necessary condition for actual simple C4-free graphs, not the canonical root. Uses W18's centered adjacency estimate and G16's global degree/leave concentration. W103's rounded indicator cuts and G16's signed-weight separation retain their attribution. Unlike the previous degree-waterfill optimization, this gives a signed degree-histogram-only obstruction with a provably bounded negative cross-leave contribution. No bibliographic priority claim.

Let G have N vertices, adjacency A, degrees g_v, minimum d>=2, zero-codegree leave L, leave degrees ell_v, mean degree mu and V=sum(g_v-mu)^2. Write K=N-2-d(d-2). The two-step count gives ell_v=N-1-sum_{u~v}(g_u-1), so g_v-1+ell_v<=K. For any centered real vector x, A^2=J+diag(g-1)-L and -2xy<=x^2+y^2 imply ||Ax||^2<=K||x||^2.

For a degree class H of size h and degree D let R_H=sum_H ell_v. With x=g-mu*1,
R_H=h(N-1-D(mu-1))-<1_H,Ax>. Since <1,Ax>=<g,x>=V, subtract (h/N)1 and apply Cauchy-Schwarz:
    R_H <= h(N-1-D(mu-1)) - hV/N + sqrt(h(1-h/N) K V). (1)
The weaker bound without centering is h(N-1-D(mu-1))+sqrt(h K V).
For disjoint H,T and nonnegative a,b put w=a*1_H-b*1_T, S=sum w, U=sum g*w, Q=sum(g-1)w^2. Writing e_H,e_T,e_HT for internal and crossing leave edges, Cauchy-Schwarz gives
    U^2 <= N||Aw||^2 = N(S^2+Q-2a^2 e_H-2b^2 e_T+2ab e_HT)
        <= N(S^2+Q+2ab min(R_H,R_T)). (2)
Equation (1) makes (2) depend only on the histogram. It is not legitimate to simply discard the signed leave term.

## Exact infinite separation
For every integer t>=450000 put N=(t+1)^2, h=floor(7N/30), with h vertices of degree t-3, N-2h of degree t, and h of degree t+3. The degree sum tN is even. Then mu=t, V=18h, d=t-3, K=10t-16, and for the high class N-1-(t+3)(t-1)=3. By (1),
    R_H<=3h+h sqrt(18K)<=h(3+t/50),
because 18K<=180t<=t^2/2500.
Take w=6 on H, -1 on the low class, zero elsewhere. Then S=5h, U=(5t+21)h, Q=(37t+68)h. The necessary (2) simplifies after cancellation of h>0 to
    h(160t+416)<=N(37t+104+6t/25).
But h>=7N/30-1 gives
    h(160t+416)/N-(37t+104+6t/25)
       >=7t/75-104/15-(160t+416)/N>0,
as t>=450000 and 160t+416<N. Exact contradiction.

For comparison, every nonnegative degree-only test U^2<=N(S^2+Q) passes: weighted Cauchy-Schwarz bounds the ratio U^2/(S^2+Q) by F_tau=tau^2+sum(g-tau)_+^2/(g-1). Use tau=t-9/23. The low class contributes zero, middle and high numerators (9/23)^2 and (78/23)^2. The coefficient of h is
    (78/23)^2/(t+2)-2(9/23)^2/(t-1)=18(329t-356)/(529(t-1)(t+2))>0.
Replace h by 7N/30 to get F*, then
    N-F*=2(23t^3+819t^2-3231t+1093)/(2645(t-1)(t+2))>0
for t>=4. Hence the new bound separates from the entire previous nonnegative degree-only waterfill family, not merely indicators. No claim of separation from all leave-dependent tests.

For every fixed integer H2 offset c>=3 set t=k+c along even k tending to infinity. The prescribed min degree t-3>=k, N=(k+c+1)^2 is the lower endpoint of the actual H2 band. This excludes a family of irregular degree histograms, not every graph at any of these orders. No regular-case or root solution.

## Limiting statement
At N=k^2+(alpha-1)k+O(1), excess distribution p_j and beta=E[J], (1), including its corresponding lower bound, gives R_j/(Nk)->p_j(alpha-j-beta), with O(k^-1/2) centered error. Let f=a on excess i, -b on j, zero elsewhere, F=E[f]. Expanding (2) gives
    2F E[Jf]-(alpha-1)F^2-E[f^2]
      <=2ab min(p_i(alpha-i-beta),p_j(alpha-j-beta)).
For alpha=2c+3, masses (7/30,8/15,7/30) on (c-3,c,c+3) have beta=c. The high class has zero normalized leave degree. With a=6,b=1 the left side is 7/90, right side zero. The previous optimum equals alpha-1-2/115. This separation holds under vanishing perturbations of the masses and degrees in the limiting sense. The finite exact threshold above supplies a direct certificate for prescribed counts.

## Verification
Exact Python audit: 17 atlas graphs (1,608 capacity checks, 44,200 signed checks), five odd-prime polarity graphs (10 capacity checks and 20 signed checks), three disjoint unions of polarity graphs and a triangle (9 capacity checks, 36 signed checks, including 9 cases where dropping the cross term gives a false necessary condition), 108 finite histogram certificates t>=450000. Repeat run byte-identical.
Lean candidate covers scalar signed cut, finite contradiction, and both limiting arithmetic values. The full graph theorem remains mathematical, not kernel-formalized. Strict checker receipt pending.
