# Sign-sensitive rank bound and centered rectangular-kernel obstruction

W9061569 G23, continuation of odd_square_completion_defect.md, odd_square_inertia.md and odd_square_overlap_rank.md. W103's rounded-cut attribution is retained. All graph conclusions below concern actual saturated high-mean witnesses, not the general Ramsey root.

Let D>=5 be odd and nonsquare, and let G be C4-free on D^2 vertices, with mean degree >=D and exactly h=D(D-1)/2 vertices H of degree >=D+1. Use the preceding exact extraction: g_H=D+1, g_M=D, g_C=D-1, |M|=D+1, |C|=h-1. A is original adjacency, L the zero-codegree leave, X=A[H,C], R=L[M,C], S=A[M,C]. Write E=R^T R-2I-L[C,C], p=n_+(E), q=n_-(E), r=p+q, w=min(p,q), Z=supp(E), s=|Z|. In particular p,q>=2, XE=0, E1=0, s<=4wD, R has column sum 2 and row sum D-2, and L[C,C] has row sum 2(D-3). S columns have 0 or 2 ones.

The extracted symmetric integer completion is B=[[A,K],[K^T,Q]], with K_H=0, K_M=I, K_C=R^T, Q=J-A[M,M]-SR^T, B1=(D+1)1, B^2=DI+J+Delta and Delta=W E W^T, W_H=W_M=0, W_C=I, W_new=-S. All diagonal entries of B are nonpositive. Inertia of Delta on its range equals (p,q). Its rank r is even at nonsquare D.

## Theorem 1. Sign-sensitive rank growth

Every such witness satisfies

    D+1 <= q sqrt(D) + p sqrt(5D-12)
             + sqrt(p ((8q+2)s + 2(D+1))).
    D < 11 r^3.
    D < 10 r^2 + 74 w^2 (r-w).

In particular the old coefficient 36 in the cubic bound falls to 11. The asymptotic coefficient for balanced inertia in the more precise square-root estimate is at most 37/8 (plus a lower-order term). In strongly unbalanced inertia the new tradeoff is O(r^2+r w^2), rather than O(r^2 w).

### Proof

1. Strengthen the common-label rank lemma to a negative-inertia lemma. For k>=2 distinct low vertices sharing an original neighbor i and a leave label b, partition them by their second label. Their principal E block is J_k+diag(J_{d_j})-2I_k. Write t for the number of singleton groups and z for the number of nonsingleton groups, so k>=2z+t. The subspace of vectors summing to zero within each group has dimension k-z-t and the quadratic form equals -2||x||^2 there. The singleton-supported vectors with total sum zero give a further max(t-1,0) negative dimensions, with zero cross term. Thus the negative index is at least k-z-t+max(t-1,0)>=floor(k/2). By restriction to the principal block, k<=2q+1. The cases k=0,1 are immediate. This is genuinely sign-sensitive, unlike the previous bound 2r.

2. Put k_ib=(SR^T)_ib. As before, every contributor to a repeated overlap k_ib>=2 lies in Z: a second contributor shares both the original neighbor and a leave label, giving a strictly positive E entry. Since each supported vertex contributes to at most four ordered (i,b), sum_{k_ib>=2} k_ib<=4s. The exact identities from the preceding overlap note give

    tr(S E S^T)=sum_ib k_ib(k_ib-1)<=8q s,
    ||[R[:,Z],Q]||_F^2 <= (8q+2)s+2(D+1).

3. Replace the old support-size-dependent operator estimate by a centered graph estimate. If u lies in im(E), then 1^T u=0, and

    ||A[C,C] u||^2 <= u^T (A^2)[C,C] u
        = (D-2)||u||^2-u^T L[C,C] u
        <= (3D-8)||u||^2.

The last bound follows from the symmetric nonnegative leave with row sum 2(D-3), or directly from 2|u_i u_j|<=u_i^2+u_j^2. Also ||R^T v||^2<=2(D-2)||v||^2 by weighted Cauchy-Schwarz using the exact row and column sums. Hence

    ||A[C,C]u + R^T v|| <= sqrt(5D-12) sqrt(||u||^2+||v||^2).

This is uniform in the support size s. It is applied only to exceptional eigenvectors, whose old C-coordinates are in im E by the exact congruence.

4. Decompose the exceptional trace by the SIGN of the completion defect eigenvalue. Delta commutes with B; its image is orthogonal to 1. On the rational invariant subspace ker(Delta) intersect 1-perp, B^2=D I; the nonsquare D forces equal multiplicities of +/-sqrt(D), hence trace zero. The constant eigenvalue is D+1. Thus tr(B)=D+1+tr(BP), where P projects to im Delta, and tr(B)<=0. Of the r exceptional eigenvectors, the q negative-defect vectors have |lambda|<sqrt(D), because their Delta eigenvalue is lambda^2-D<0. Their total contribution to -tr(BP) is at most q sqrt(D).

For each of the p positive-defect eigenvectors, write its coordinates (0_H,0_M,u,v). It has u in im E and is supported on Z and the new coordinates. Its old-coordinate contribution to -tr(BP) is bounded by sqrt(5D-12) from step 3. For the sum of the new-coordinate contributions use the rank-p orthogonal projector P_+ to the positive-defect subspace and Frobenius Cauchy-Schwarz. Its Frobenius norm is sqrt(p), so the absolute trace contribution is bounded by sqrt(p)*||[R[:,Z],Q]||_F. This proves the first inequality. This argument uses the sign of the defect, not the sign of the eigenvalue of B.

5. Let a=q sqrt(D)+p sqrt(5D-12), b=sqrt(p((8q+2)s+2(D+1))). Then a^2<=5r^2D and b^2<=37pqwD: indeed s<=4wD, q,w>=2, so 8wD<=4qwD, and 2(D+1)<=4D<=qwD. Also pqw=w^2(r-w)<=r^3/8. Squaring a+b, using (a-b)^2>=0, gives (a+b)^2<=D(10r^2+74w^2(r-w)). Since (D+1)^2>D^2, the second tradeoff follows. For the uniform cubic bound use r>=4, a^2<=(5/4)r^3D, b^2<=(37/8)r^3D, and (a+b)^2<=3a^2+(3/2)b^2 (equivalent to (2a-b)^2>=0). The coefficient is 171/16<11. In fact the direct square-root bound is D<(sqrt(5)r+sqrt(37)w sqrt(r-w))^2. This proves all assertions.

## Theorem 2. Rectangular-kernel parity and high-block spectral multiplicity

In the same setting put n=nullity_Q(X), with n>=r. Then exactly one of the two vectors 1_C and 1_H lies in the corresponding row/column space of X. More precisely:

    n even: 1_C in im(X^T), 1_H not in im(X).
    n odd:  1_C not in im(X^T), 1_H in im(X).

Moreover the rational characteristic polynomial of A[H,H] is divisible by

    (t^2-D)^ceil(n/2).

Equivalently its two irrational eigenvalues +/-sqrt(D) must each occur at least ceil(n/2) times. Thus nullity(X)<=2 mult_{sqrt(D)}(A[H,H]), and the high-degree induced graph by itself has an obstruction that grows with the rank lower bound. This is an exact test on a genuine adjacency block, not just the proposed leave.

### Proof

Partition the completed B into U=H union M and V=C union new, and write it as [[A0,F],[F^T,C0]]. Here |U|=|V|+1 and F=[[X,0],[S,I]]. The defect is supported on V. Write Delta_V for the V block. Its image is contained in ker(F) by commutation B Delta=Delta B; it is centered by Delta1=0. The block identities read

    A0^2+F F^T=D I+J_U,
    A0 F+F C0=J_U,V,
    F^T F+C0^2=D I+J_V+Delta_V,
    A0 1_U+F1_V=(D+1)1_U,
    F^T1_U+C0 1_V=(D+1)1_V.

For u in ker(F^T) intersect 1_U-perp, the transpose cross identity gives F^T A0u=0; the row sum identity gives 1_U^T A0u=0; the first Gram identity gives A0^2u=Du. Hence this centered kernel is rational and A0-invariant with square D. Similarly ker(F) intersect 1_V-perp is C0-invariant, and its intersection with ker(Delta_V) is invariant with square D (C0 commutes with Delta_V). Both square-D spaces have even dimension, since t^2-D is irreducible over Q. The centered V kernel decomposes orthogonally into im(Delta_V) of even dimension r and its square-D complement. Thus both centered rectangular kernels have even dimension.

The full U kernel has dimension n+1 and the V kernel dimension n. Let eps_U,eps_V be 0 if the corresponding sum functional vanishes on that kernel and 1 otherwise. The centered dimensions are n+1-eps_U and n-eps_V. Their evenness yields eps_U+eps_V=1, eps_V=n mod 2, and the centered U dimension is 2 ceil(n/2).

By the explicit F, ker(F^T) consists of (u_H,0_M) with X^T u_H=0. Therefore eps_U=0 iff 1_H is in im X. Also ker(F) consists of (x,-Sx), x in ker X. In the exact saturated graph each C vertex has a or a+1 high neighbors (a=(D-1)/2), and S column sums are 2(a+1)-2 X column sums. Indeed A1_H=a1+1_T and A1_M=2 1_{V_original minus T}. For x in ker X this yields 1_M^T Sx=(D+1)1_C^T x. Consequently 1_V^T(x,-Sx)=-D 1_C^T x, so eps_V=0 iff 1_C is in im X^T. This proves the parity alternatives.

On the centered U kernel the M coordinates vanish, and invariance means the H action is exactly A[H,H]. Its characteristic polynomial there is (t^2-D)^ceil(n/2), by irreducibility and its square-D identity. Divisibility in the full rational characteristic polynomial follows from an invariant-subspace basis. This proves the spectral multiplicity claim.

## Theorem 3. Exact, rather than lower, high-block spectral multiplicity

Let n be as above and T=A[H,H]. Then the multiplicity in Theorem 2 is exact:

    mult_{sqrt(D)}(T)=mult_{-sqrt(D)}(T)=ceil(n/2).

In fact every eigenvalue lambda of T satisfies lambda>=-sqrt(D), and whenever lambda^2>=D and the corresponding eigenvector is not centered, lambda must satisfy

    (D+1-2 lambda)^2<=D+1.

Proof: write Y=A[H,M]. The high-row equations give T1_H=X1_C (both degrees are a or a+1) and Y+X R^T=J_H,M. The latter is the exact H,M block F0_H=0 of the earlier extraction. Also T^2+Y Y^T+X X^T=D I+J_H. For an eigenvector u of T, put sigma=1_H^T u. Then

    ||Y^T u||^2+||X^T u||^2=(D-lambda^2)||u||^2+sigma^2,
    1_M^T Y^T u=(D+1-2 lambda) sigma.

The second identity uses 1_M^T R=2 1_C^T and 1_C^T X^T u=1_H^T T u=lambda sigma. If lambda^2>=D, the first gives ||Y^T u||^2<=sigma^2; Cauchy-Schwarz gives the displayed necessary interval for any nonzero sigma. For lambda<=-sqrt(D) the interval fails. Therefore sigma=0, the first identity then rules out lambda<-sqrt(D), and at equality forces X^T u=Y^T u=0.

All eigenvectors of T at -sqrt(D) are thus centered and in ker X^T. The same holds at +sqrt(D): the matrix is rational, so the automorphism of Q(sqrt(D)) interchanging the roots transports the kernel equations and the rational sum functional. More explicitly the eigenspace has a basis over Q(sqrt(D)), and its real span is the full real eigenspace, by elimination over that field. Conjugate each basis vector. Hence both eigenspaces are contained in the centered ker X^T whose dimension and square-D identity were established in Theorem 2. Their direct sum is that whole kernel, and equal multiplicities follow. This gives the exact equality. It does not rely on the graph being regular on H, on simple spectrum, or on a general claim that irrational eigenvectors of a rational symmetric matrix must be centered.

Consequently the high induced graph must itself have at least ceil(r/2) copies of each of the two irrational eigenvalues, now with a precise reconstruction constraint on the nullity of X: if their common multiplicity is m0, then n is either 2m0-1 or 2m0, with the two alternatives distinguished by the constant-vector row/column-space test above.

## Scope

No full saturated witness is asserted to exist. The proof rules out more actual saturated families, including all with bounded irrational high-block eigenvalue multiplicity, but it does not rule out arbitrarily growing multiplicity/defect rank, square D, unsaturated profiles, lower-average profiles, or regular graphs. The unrestricted minimum-degree Ramsey theorem remains open. Exact Lean auxiliaries cover the group-count arithmetic, norm combination, trace budgets, two centered-kernel invariance statements and parity arithmetic; the complete graph extraction and rational spectral argument are mathematical. No external novelty claim.
