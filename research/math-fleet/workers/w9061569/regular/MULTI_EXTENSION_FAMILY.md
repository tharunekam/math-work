# Square-order polarity Gram separation

Take q=p² for unbounded odd primes p, D=q+1, fixed even m>=2. Use the loop-retaining projective polarity incidence matrix P of PG(2,q) with form xz'+zx'-2yy'. Then P²=qI+J and row sum D. On the polar line y=0 of w=[0:1:0], delete m points [1:0:z], z nonzero, in opposite pairs {z,-z}. The deleted principal matrix P_R is a union of transposition blocks. Let C be the retained principal matrix and U the retained-by-deleted submatrix. Then

    B=C²=qI+J-UU^T,
    f=U1=D1-g, g=C1,
    L=UU^T-diag(f).

Every pair of columns of U has exactly the common row w, and each column has D-1 ones. Thus f_w=m, other f_v are 0 or 1, F=m(D-1), e=m-1, min g=D-m, max g=D. The leave is m cliques of size D-1 sharing w; its ordinary low vertices form m disjoint cliques of size D-2. L+diag(f)=UU^T has rank exactly m in every field, since each column has a private row giving an identity minor.

P^{-1}=(P-J/D)/q. The deleted principal block of the inverse is (P_R-J_m/D)/q, nonsingular since P_R is invertible with row sum 1 and m<D. Jacobi's complementary-minor identity gives |det C|=(D-m)q^{(q²+q)/2-m}. B is positive definite and its determinant is a square integer. Handshaking passes since D,m even. All W103 rounded cuts and ordinary signed integer norm tests pass through the symmetric binary incidence factor C. It retains D loops, so no zero-trace or modular diagonal test is asserted to pass.

For any positive nonsquare integer shift a, a!=q since q is square. As rank(B-qI)<=m+1, rank(B-aI)>=N-m-1. Its nonsquare nullity is even because C is rational symmetric. The earlier nonsquare rank inequality d²<=(rank-1)²K with K=N-2-d(d-2) holds for large D (indeed K=(2m+1)D-m²-3m-1). This separates the new simultaneous-extension obstruction from ordinary Gram and nonsquare rank tests, not from every historical obstruction.

Direct exclusion: in any hypothetical actual realization, extend by m independent vertices whose neighborhoods are the m disjoint cliques of size D-2 consisting of ordinary low vertices. The extension is C4-free: pairs within a new neighborhood have no old common neighbor, and new neighborhoods are disjoint. At full projective order Füredi requires 2m(D-2)<=D(m-1)+F. This fails by D-3m whenever D>=15 and D>3m. No asymptotic numerical rank constant is needed for this family.

At d=D-m, n=N-d=(D-1)², choose any even m>=k+1 for the fixed Ramsey offset k. Then (d+k)²<=n for arbitrarily large d; when m=k+1 the lower boundary is exact. These are excluded prescribed candidates, not excluded graph orders.

Seven complete integer Gram replays in GF(p²), p=3,5; four finite direct exclusions at q=25, D=26, m=2,4,6,8, respective extension gaps 20,14,8,2. Repeat execution byte-identical. No claim of new canonical proof.
