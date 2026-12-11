# A growing rank obstruction for odd-square signed completion defects

W9061569 G23 continuation of odd_square_rank_four_trace.md, odd_square_inertia.md and odd_square_completion_defect.md. Preserve W103's rounded-cut attribution. This is a theorem about actual high-mean saturated odd-square graphs, conditional on those extraction hypotheses; not the unrestricted Ramsey root.

## Theorem

Let D>=5 be odd and nonsquare. Suppose a simple C4-free graph on D^2 vertices has mean at least D and exactly D(D-1)/2 vertices of degree at least D+1. In the exact extracted data of odd_square_completion_defect.md let E=E_C, X=A[H,C], r=rank(E), Z the nonzero-row support, s=|Z|. Then r is even and

    r > D^(1/6)/12,             nullity(X)>=r.

In particular every fixed defect rank is eventually excluded along odd nonsquare D; this does not just exclude rank four. The previous rank-four trace theorem plus parity gives r>=6 for D>=7396. No unrestricted minimum-degree conclusion is claimed.

## 1. Exact setup and arbitrary threshold

Recall E is symmetric hollow balanced, integral, nonzero, XE=0, with entries -1,0,1,2. Each C vertex has two middle labels (the column of R=L[M,C]); each label occurs D-2 times. Each S=A[M,C] column has weight at most two. The exact completion B=[[A,K],[K^T,Q]] is symmetric integral of order N'=D^2+D+1, B1=(D+1)1 and

    B^2=D I+J+Delta,   Delta=W E W^T,
    W_H=W_M=0, W_C=I, W_new=-S,
    Q=J_m-A[M,M]-S R^T,  m=D+1.

Here Q is symmetric, Q_ii=1-u_i<=0 by odd original neighborhood matching, and rank Delta=r. From the high-neighborhood zero-block/sparse-column proof of odd_square_inertia.md, if w=min(n_+(E),n_-(E)), each high neighborhood contains at most 4w supported C vertices, every C vertex has at least a=(D-1)/2 high neighbors, and hence

    s<=4wD<=2rD.                 (1)

Choose ANY positive integer T. For each middle label b let z_b count supported C vertices carrying it. Define heavy labels B0={b:z_b>T}, b0=|B0|. Since sum z_b=2s,

    b0*T<=2s<=4rD.              (2)

Put k=S R^T, which is symmetric. If k_ib>=2, every contributing C vertex c is supported: it shares original neighbor i and leave label b with a distinct contributing vertex, so its corresponding E entry is positive. Thus k_ib<=z_b and by symmetry k_ib<=z_i. For i outside B0, k_ib>=2 implies k_ib<=T. The exact repeated-overlap identity from odd_square_rank_four_trace.md gives

    G_ii=(S E S^T)_ii=sum_b k_ib(k_ib-1),
    sum_{i outside B0} G_ii <= (T-1)*4s.       (3)

Indeed k(k-1)<=(T-1)k for repeated overlaps, and total repeated-overlap mass on these rows is bounded by sum_{c in Z}(sum_i S_ic)(sum_b R_bc)<=4s. Reading the new-new diagonal of B^2 and using symmetry gives

    ||Q[M minus B0,M]||_F^2 <= 2(D+1)+4(T-1)s. (4)

## 2. Projected trace: use a Frobenius bound only on the new light rows

Let P be orthogonal projection onto im Delta. It commutes with B, since Delta=B^2-DI-J and B commutes with J. Delta1=0. The range of P is supported on U0=Z old coordinates together with the m new coordinates. Let P0 be the coordinate projection onto U0, O the coordinate projection onto the old Z, L0 onto the new light coordinates, and H0 onto the new heavy coordinates. These disjoint projections sum to P0. For any eigenbasis v_j of B on im Delta, with eigenvalues lambda_j, trace(P_I BP)=sum_j lambda_j ||P_I v_j||^2 for each of these coordinate projections.

The compression of B to U0 is [[A_Z,R_Z^T],[R_Z,Q]]. Every off-diagonal entry of A_Z^2 is at most one, its diagonal at most D-1, so ||A_Z||^2<=(2r+1)D by (1) and the maximum row sum bound. Also ||R_Z||^2<=2D by its row and column sums. The old row block consequently satisfies

    ||O B P0||^2 <= (2r+3)D.

For every unit eigenvector v_j in im Delta, |lambda_j| ||O v_j||<=||(O B P0)||. Summing its contribution, using ||O v_j||<=1, gives

    trace(O BP) >= -r sqrt((2r+3)D).          (5)

The new light row block is bounded more efficiently by its Frobenius norm. Since ||R_Z||_F^2=2s, (4) yields

    ||L0 B P0||_F^2 <= 2s+2(D+1)+4(T-1)s.
    
The exact identity trace(L0 BP)=sum_{i new light,j in U0} B_ij P_ji, and ||P||_F^2=rank P=r, imply by Cauchy-Schwarz

    trace(L0 BP) >= -sqrt(r[2s+2(D+1)+4(T-1)s]).    (6)

This saves a factor sqrt(r) compared with applying the light-row norm separately to each eigenvector.

## 3. Nonsquare spectral parity and trace subtraction

The rational space ker Delta intersect 1^perp is B-invariant and has B^2=D I. Its rational characteristic polynomial is a power of the irreducible t^2-D, so its dimension is even and its trace zero. That dimension is N'-1-r=D(D+1)-r. Therefore r is even, and

    trace(B)=D+1+trace(BP).                       (7)

On the orthogonal complement of im Delta the constant vector has eigenvalue D+1 and the remaining spectrum lies in {+sqrt(D),-sqrt(D)}. For the b0 heavy new coordinate vectors the squared constant projections are exactly 1/N'. Thus

    trace(H0 B(I-P)) <= b0 sqrt(D)+b0(D+1)/N'.

Since b0<=D+1, the latter constant term is <2, as (D+1)^2<2(D^2+D+1). Splitting (7) into O,L0,H0 and subtracting trace(H0 B)=trace Q[B0,B0] cancels the entire heavy exceptional trace. The remaining diagonal trace of Q is nonpositive. Equations (5),(6) yield the exact necessary inequality

    D+1 <= r sqrt((2r+3)D)
          + sqrt(r[2s+2(D+1)+4(T-1)s])
          + b0 sqrt(D)+b0(D+1)/N'.              (8)

No assumption of nonnegative Q, numerical spectral approximation, or rank-four local geometry is needed.

## 4. Optimize the cutoff and obtain a polynomial rank gap

Write x=D^(1/6)>=1 and take T=ceil(x^4), so x^4<=T<=2x^4. Assume for contradiction 12r<=x. Because r>=1, x>=12. In particular r<=x and 2r+3<=5x^4<=9x^4. The first term in (8) is at most 3r x^5.

By (1), r>=1 and D>=1,

    2s+2(D+1)+4(T-1)s
       = (4T-2)s+2(D+1)
       <= (4T-2)*2rD+4rD
       = 8rDT.

The second term in (8) is at most sqrt(8r^2 D T)<=4r x^5. Equation (2) bounds the third term by 4rD sqrt(D)/T<=4r x^5. The last term is strictly below 2. Hence (8) implies

    D+1 < 11r x^5+2 <= (11/12)D+2.

This requires D<12, contradicting x>=12 (indeed D>=12^6). Thus 12r>x. Since XE=0, nullity(X)>=r. Together with even rank, this gives a growing necessary nullity at actual nonsquare odd square orders.

## Limits

This proves a general rank-growth result for the saturated high-mean family only. It does not exclude large-rank defects, square D, regular graphs, nonsaturated or low-average witnesses, nor establish universal forbidden orders for each c. The lower bound's constant is conservative. The spectral/graph extraction is mathematical; any separate Lean scalar checks do not by themselves formalize the entire theorem. External novelty not established.
