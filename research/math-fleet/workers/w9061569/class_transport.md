# Full degree-class leave transport, independent continuation

The G18 lease expired at 2026-12-09T23:29:09.395477Z, and guarded heartbeat 48425639336 was still queued when inspected. The G18 worker HEAD was 944c45742fb21b3c4ff39e62bb6f4df33ee33449. No worker-branch or registry mutation is assumed authorized while the lease is expired. This is mathematical research, not a proof of the exact root. W103's rounded cuts and W18's centered adjacency bound retain their attribution.

## Partition identity and optimal leave correction
For a simple C4-free graph, A^2=J+diag(g-1)-L, where g is the degree vector and L is the zero-codegree leave. For a partition with indicator matrix X, let h=X^T1, u=X^Tg, d=u-h, C=diag(h), P=X^TAX, M=X^TLX. Then F=diag(d)+hh^T-M=X^TA^2X and exactly

    F-PC^{-1}P=(AX-XC^{-1}P)^T(AX-XC^{-1}P) >= 0.

Projection only onto constants gives F-uu^T/N>=0. Thus for all real w,

    (u^T w)^2/N <= (h^T w)^2+sum_i d_i w_i^2-w^T M w.

M is symmetric nonnegative with marginal r=M1, the total leave degrees by class. The minimum of w^T B w over nonnegative real B with both marginals r is given by reverse quantile coupling: sort w in increasing order, s_i=sum_{j<=i}r_j and R=sum r; take B_ij=length([s_{i-1},s_i] intersect [R-s_j,R-s_{j-1}]). The formula is symmetric. A transfer from positive cells (i,j),(i',j'), i<i',j<j', to (i,j'),(i',j) decreases cost by the transferred mass times (w_i'-w_i)(w_j'-w_j). Starting at the first remaining row and last remaining column, this fills that cell up to its available marginal without increasing cost, and induction gives the reversed greedy coupling. The result holds for real marginals, ties and zero masses. Denote this minimum Q(r,w). It relaxes integer/parity constraints and is continuous and homogeneous in r.

At N=t^2+(alpha-1)t+O(1), bounded excesses j and degree fractions p_j, beta=sum p_j j, the previous centered adjacency bound implies r_i/(Nt)->q_i=p_i(alpha-beta-j_i) (error O(t^{-1/2}) for exact fixed fractions). Taking subsequences of normalized leave blocks gives a necessary common symmetric nonnegative matrix M0 with M0*1=q and S-M0>=0, where S_ij=p_i delta_ij+(alpha-1-j_i-j_j)p_i p_j. In particular w^TSw>=Q(q,w). This is necessary, not sufficient for graph realization.

## Infinite separation, exact finite bound
Take j=(0,1,2,4), p=(38,163,398,401)/1000, alpha=6571/1000, beta=2563/1000, variance=1602031/1000000. Then q=(152304,490304,799184,3208)/1000000. With w=(-3,-1,0,9), Q(q,w)=-54q_4: the high class pairs with the lowest, residual negative masses pair with zero, and the remaining zero mass pairs with itself. Direct rational substitution gives w^TSw-Q=-6596881/62500000.

All prior nonnegative degree-only waterfill inequalities pass: tau shift=1400/799, C=sum p(j-tau)_+^2=12047/5875, slack alpha-1-2tau-C=12837/799000>0. All 25 unordered disjoint nonempty pairs of unions I,J of complete degree classes pass the previous corrected signed two-weight bound. In detail, d=S(I,I), e=S(J,J), v=S(I,J)-min(q(I),q(J)); d,e>=1/1000, d,e,|v|<10, and d e-max(v,0)^2>=3109663973/62500000000000>1/25000. These imply d a^2+e b^2-2v ab>=0 for all a,b>=0. This is not a claim about tests splitting individual degree classes or a prescribed leave's integer cuts.

For every integer t>=10^12 let N=2000 ceil((t^2+5571t/1000)/2000)=t^2+5571t/1000+r, 0<=r<2000. Exact counts Np_i are integral and degree sum is even. K=N-2-t(t-2)<=8t. By the earlier uncentered class capacity estimate, the total high-class leave degree R_H satisfies

    R_H/N <= (401/125000)t+(401/1000)(r-1-4(beta-1))+sqrt(6t),

since p_H*8*variance<6. All negative contributions to w^T M w are across the high class and at worst -27 per orientation, so w^TMw>=-54 R_H. Put s=833/250, z=14273/1000, a=16493/500, b=97101/1000. The necessary inequality is

    (st+z)^2 <= s^2N+at+b+54 R_H/N.

Using the preceding upper bound, left minus right is at least

    (6596881/62500000)t+263652337/1000000-(511816/15625)r-54 sqrt(6t)
    > (1/10)t-66000 >0,

as sqrt(6t)<=t/10000. Contradiction.

Finite old tests pass: for waterfill the active denominators t+1,t+3>=t, so its slack is at least (12837/799000)t+r-tau^2-(5571/1000+r/t)C>0. For two-weight union tests, finite normalized incidence is S+E/t, E_ij=p_i(j_i-1)delta_ij+p_i p_j(r-j_i j_j); all aggregate |E(I,J)|<=2020. Dropping the nonnegative square-root part of the centered capacity upper bound gives a smaller cap differing from q(I) by at most 2020/t (explicit correction [r p(I)-p(I)-(beta-1)sum_I p_i j_i-var p(I)]/t). The coefficients d,e,v differ from limiting values by <=4040/t<10^-8; determinant changes by at most 40*10^-8+2*10^-16<1/25000. Restoring the square-root term only weakens the previous tests. Thus all stated tests pass for these exact finite profiles.

For every fixed offset c>=0 take arbitrarily large t≡c mod2 and k=t-c even. Minimum degree t>=k and (k+c+1)^2=(t+1)^2<=N<(t+3)^2=(k+c+3)^2. This excludes a four-class family at infinitely many H2 orders for every c. It does not exclude all witnesses, including regular witnesses.

## Local replay
Exact integer/rational Python audit passed twice byte-identically. 204 actual C4-free graph controls (184 irregular), 612 partitions, 31,688 signed directions, 19,218 strict improvements in the relaxed transport comparison, 1,794 exact Cauchy equalities; 3,375 exhaustive transport cases, 14,375 matrix comparisons; 108 finite profiles, 2,700 union-pair tests, 1,010 H2 placements.
Full local proof SHA256 6c020336d49d7ff5198d1889432e15ca7153806127d8458c559620ae0efe9f36; Python audit SHA256 35cb0e7a147f0498a96077c2ee5eb8a6b8d568ec98176961c33ecd22f9824013; JSON SHA256 8efbe0c80e736f2dfc24e93ce8545b2215c2db344b6f5dabc1075a1d23bdb61c. Complete audit files available in the local research deliverable.
Formal candidate ClassTransport.lean contains four scalar declarations; do not claim graph-level kernel formalization. Root open.
