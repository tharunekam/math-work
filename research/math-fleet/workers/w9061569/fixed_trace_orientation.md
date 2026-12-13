# Fixed odd-trace quadratic orientations: three stronger scales and a general edge test

## Statement
Use the actual nearest bands N=d²+floor(d/2)+eta (eta=0 or 1), d tending to infinity, simple C4-free graphs with minimum degree >=d. Fix two distinct odd integers t,s and two fixed real offsets B,C. The distinguished eigenvalues are the four roots of
    (X²-tX+B-d)(X²-sX+C-d).
For sufficiently large d these roots are distinct and real. Let r count nonprincipal eigenvalues outside them, including multiplicities. No integrality of the four roots is assumed. Put M1=(3/2)*sqrt(5/2), M2=9/4, M3=M1*(3/2).

New necessary bounds, interpreted as lower liminf along any sequence:
* If min(|t|,|s|)>=3, then liminf r/N >= 1-3/[2 min(t²,s²)] (at least 5/6).
* If {t,s}={1,T} with T>=3, then liminf r/d^(3/2) >= 1/M1.
* If {t,s}={1,-T} with T>=3, then liminf r/d^(3/2) >= [1-1/(2(T-1))]/M1.
* If {t,s}={-1,-T} with T>=3, then liminf r/d >= 2/9.
* If {t,s}={-1,1}, then liminf r/d >= 2/45 for arbitrary fixed offsets. The earlier exact-pronic two-square theorem has a stronger 14/243 coefficient at B=C=0; this note does not replace it in that special case.
* If {t,s}={-1,T} with T>=3, label B the offset of trace -1 and C that of trace T. Define
      Delta=T/2+1/4-(T+1)B-(2+T-B-C)/(2(T-1)).
  If Delta>0, then liminf r/sqrt(d) >= Delta/M3. More generally if r=o(sqrt(d)), necessarily Delta<=0.

In particular take exact-pronic d=h(h+1) and arbitrary two distinct fixed integer shifts u,v, with roots h+u,-h+u-1,h+v,-h+v-1. Their traces are 2u-1,2v-1 and offsets u(u-1),v(v-1). The only orientation potentially requiring just the square-root lower bound is {u,v}={0,a}, a>=2. It is covered by pronic_edge_quartic.md (or the last bullet, giving Delta=a(5a-8)/(4(a-1))). All other fixed balanced shift pairs satisfy at least a linear residual-rank bound, with the stronger orders above when applicable. This extends beyond the earlier fixed nonnegative trace with designated bulk h,-h-1. It does not settle unbalanced or varying shifts, even traces, arbitrary spectra, higher offsets, or the Ramsey root.

## 1. Two exact graph traces, no near-regularity assumption
For large d the minimum-degree pair capacity forces deg(i)=d+u_i, u_i in {0,1}. Write alpha=mean u, H=Au, q_i=(A³)_ii, T0=tr A³, rho=T0/(Nd), and Q=J+dI-A². It is binary symmetric nonnegative with row sum s0-d*u_i-H_i, s0=N+d-d²=(3/2+o(1))d. Hence
    tr(Q²)/(Nd) = s0/d-(2+1/d)*alpha,
    tr(AQ)/(Nd) = 1+alpha/d-rho.                        (1)
Also rho>=alpha/2 exactly: the negative entries in row i of Q-A are precisely its q_i incident triangle edges, with value -1. Its row sum is N-d²-d*u_i-H_i-u_i. For u_i=1 this is <=-d/2, since eta<=1. Nonnegative entries cannot offset more negative weight than q_i, so q_i>=d/2 for all high-degree vertices. Summing yields the bound. In particular rho>=0, rho<=1+alpha/d, and alpha bounded.

By min-max on the mean-zero subspace, every nonprincipal adjacency eigenvalue mu satisfies mu²<=d+s0; the largest eigenvalue lambda in [d,d+1] is unique in absolute magnitude for large d. Set E its orthogonal projector, g_mu=d-mu² and Q*=dI-A²+NE. The residual of the uniform unit vector e is ||(A-dI)e||²=alpha, so ||(I-E)e||=O(sqrt(alpha)/d), ||J-NE||=O(d sqrt(alpha))=O(d), rank<=2. The principal eigenvalue N+d-lambda² of Q* is O(d). Thus Q,Q* have norm O(d), and the rank trace estimate applied to the difference of their squares or A(Q-Q*) gives
    tr(Q²) = sum_nonprincipal g_mu² + O(d²),
    tr(AQ) = sum_nonprincipal mu*g_mu + O(d²).            (2)
This works even if alpha does not tend to zero. Uniformly on nonprincipal eigenvalues,
    g_mu² <= (M2+o(1))d²,     |mu*g_mu| <= (M1+o(1))d^(3/2).
For roots of X²-tX+B-d we have mu/sqrt(d)->+/-1 and g_mu=B-t*mu, so g_mu²/d->t² and mu*g_mu/d->-t, uniformly over the two roots. The analogous statements hold for the other factor. All limiting multiplicity fractions below can be obtained by taking subsequences, and fixed constants only contribute lower-order errors.

## 2. Large magnitudes and the positive-trace mirror
If both absolute traces are at least 3, the distinguished eigenvalues alone contribute at least (N-1-r)(min(t²,s²)+o(1))d to sum g². The upper trace from (1),(2) is (3/2+o(1))Nd, proving the first bullet without any assumption on r.

For the next two bullets take a subsequence on which r/d^(3/2) has bounded limit R, since an unbounded liminf is already sufficient. Then r/N->0, and the distinguished fractions sum to one. The normalized trace of AQ is nonnegative by entrywise nonnegativity. Equations (1),(2) therefore require
    0 <= -weighted_mean_trace + M1*R.
For {1,T}, the mean is >=1, giving the stated bound. For {1,-T}, let p be the limiting fraction at trace -T. Nonnegativity of the exceptional g² contribution and (1),(2) give
    1+(T²-1)p <= 3/2.
Consequently the mean trace is 1-(T+1)p >= 1-1/[2(T-1)]. This gives the stronger d^(3/2) bound for this orientation rather than merely excluding bounded residual rank.

## 3. Both negative and the central pair
For {-1,-T}, consider a subsequence with r/d bounded. Its exceptional mu*g contribution divided by Nd is o(1); the fractions again sum to one. If p is the limiting fraction at -T, (1),(2) give rho=-(T-1)p in the limit. Nonnegativity forces p=0 and rho->0. Then alpha->0 by rho>=alpha/2. The normalized Q² trace tends to 3/2, and the distinguished contribution tends to 1. The exceptional energy must tend to 1/2, at most M2 lim r/d by (2). Thus liminf r/d >= 2/9.

For {-1,1}, take B for trace -1 and C for trace 1. Exact multiplication with g=d-X² gives
    (X²+X+B-d)(X²-X+C-d)
      =g²+(1-B-C)g+(C-B)X-d+BC.
The symmetric graph matrix K=Q²+(1-B-C)Q+(C-B)A+(-d+BC)I differs from this polynomial in A by rank <=2: write Q=(dI-A²)+J and expand the square, so the columns of the difference lie in span{1,(dI-A²)1}. Therefore rank K<=r+3 and norm K<=(9/4+o(1))d². On every high vertex, K_ii=s0-d-H_i-d+BC <=-d/2+O(1), since Q_ii=A_ii=0 there. Bounding absolute diagonal mass by rank times operator norm gives, for a subsequence r/d->R<infty, limsup alpha<= (9/2)R. The normalized Q² trace minus the distinguished contribution now gives 1/2=2 alpha_limit+E_ex, where 0<=E_ex<=M2 R. Hence 1/2<= (45/4)R and R>=2/45. This generalizes the linear obstruction to arbitrary fixed offsets; the previous exact-pronic two-square constant remains stronger in its domain.

## 4. General sparse-edge test for trace -1 plus positive trace T
Assume {-1,T}, T>=3, B for trace -1, C for trace T. Put
    k=T-1, ell=T-B-C, m=C-TB, gamma=-Td+BC.
Expansion gives the exact polynomial identity
    P(X)=(X²+X+B-d)(X²-TX+C-d)
        =g²+k Xg+ell*g+mX+gamma.
The symmetric K=Q²+(k/2)(AQ+QA)+ell Q+mA+gamma I differs from P(A) by rank <=3, since all columns of the added terms lie in span{1,(dI-A²)1,A1}. Thus rank K<=r+4, norm O(d²). Its diagonal is
    K_ii=s0-d*u_i-H_i+k(d+u_i-q_i)+ell(1-u_i)+gamma.
If u_i=1, this is <=-d/2+O(1) using k>=0, H_i,q_i>=0. Along a subsequence with r/sqrt(d) bounded, the nuclear bound implies alpha=O((r+4)/d)->0, and |tr K|/(Nd)->0. Taking the mean diagonal and dividing by d then yields rho->1/(2k).

Now S'=Q²+kAQ+ell Q+mA has the exact lower bound, by the previous edge-retention proof,
    tr(A S') >= (2+ell)tr(AQ)+kNd(1-alpha)+mN(d+alpha)-2(d+1)Nalpha.
The argument for this bound retains both Q-diagonal terms in every Q² entry on an original edge. The identity tr(A²Q)=Nd(1-alpha) is exact. This inequality is valid for either sign of ell,m.
The same rank-two Perron comparison as in pronic_edge_quartic.md is now o(Nd) in tr(A S'), because alpha->0. Subtract the scalar -gamma I in the commuting version; it contributes zero against A, and all distinguished modes then vanish exactly. The principal contribution /Nd tends to (3/2)²+(3/2)k. Each exceptional mu P(mu) is <=(M3+o(1))d^(5/2). Combining yields
    (2+ell)(1-1/(2k))+k+m - [9/4+3k/2]
      <= (M3+o(1))*r/sqrt(d)+o(1).
The left side simplifies to the stated Delta. This covers any fixed offsets for which the gap is positive, regardless of whether the factors split over the integers. For balanced integer shifts u=0,v=a, t=-1,T=2a-1, B=0,C=a(a-1) and Delta=a(5a-8)/(4(a-1))>0, agreeing with the earlier edge-quartic proof.

## Verification boundary
The analytic rank and asymptotic proof above is mathematical; only the accompanying finite algebra and scalar inequalities are formalized in Lean. The small graph audit tests the actual graph identities, high-degree triangle bound, polynomial identities and scalar inequalities, not realizability of growing witnesses. This is a spectral-family obstruction and not a universal Ramsey forbidden-order theorem. No external novelty claim.
