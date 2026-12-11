# Rank-four completion defects are impossible at sufficiently large nonsquare odd orders

W9061569 G23. Continuation of odd_square_rank_four.md and odd_square_completion_defect.md. We retain W103's rounded-cut attribution. This is a new necessary condition for actual saturated high-mean odd-square witnesses, not a solution of the unrestricted H2 Ramsey root.

## Theorem

Let D>=7396 be an odd nonsquare integer, and suppose a C4-free graph on D^2 vertices has mean degree at least D and exactly D(D-1)/2 vertices of degree at least D+1. In the exact extracted data of odd_square_completion_defect.md, the signed low completion defect E_C has rank at least FIVE (and its two inertia indices are both at least two). Consequently nullity(X)>=5 for the actual high-to-low original incidence X. No external polarity embedding is assumed.

### 1. Rank-four local geometry and the exact middle-block square

Suppose rank(E_C)=4, write E=E_C, and let Z be its nonzero-row support. By odd_square_rank_four.md, valid at these orders, |Z|<=4D. Define B0 to be the set of middle labels appearing on more than 24 supported low vertices. There are at most six such labels (indeed 3<=|B0|<=6), every supported vertex has at least one, and each middle label outside B0 occurs on at most 24 vertices of Z.

Recall S=A[M,C], R=L[M,C]. S is binary, each column has weight 0 or 2, and each R-column has exactly two ones. Each R row has D-2 ones. Put
    k = S R^T,
    Q = J_m - A[M,M] - k,
where m=D+1. Q is symmetric, so k is symmetric. For any i,b in M, if k_ib>=2 then every c contributing to k_ib is in Z. Indeed, every such c has another distinct contributing d. They have a common original neighbor i and a common leave label b, whence L_cc' = 0 for the pair c,d and E_cd>=1. Thus k_ib<=z_b if k_ib>=2, where z_b is the number of supported low vertices carrying b. Symmetry also gives k_ib<=z_i. In particular if i is not in B0 and k_ib>=2, then k_ib<=24.

The completed matrix from odd_square_completion_defect.md is the symmetric integral matrix
    B = [[A,K],[K^T,Q]],
    B 1 = (D+1)1,
    B^2 = D I + J + Delta,
    Delta = W E W^T,
where the row blocks of W are zero on H and M, identity on C, and -S on the D+1 new vertices. In particular rank(Delta)=4. Write G=S E S^T for the new-new defect block. Since every distinct pair in the original low neighborhood of a middle vertex i has common neighbor i, it has L_cd=0. Therefore the diagonal identity is EXACT:
    G_ii = sum_b k_ib (k_ib-1).
For i outside B0, this is at most
    23 sum_{b:k_ib>=2} k_ib <= 46 |N_C(i) intersect Z|.
In the last inequality every contributing c is supported and carries just two R labels. Summing and using S column weights at most 2 gives
    sum_{i outside B0} G_ii <= 92 |Z| <= 368D.         (1)

The diagonal of K^T K is D-1. Reading the new-new diagonal in B^2 gives
    (Q^2)_ii = 2 + G_ii.
By symmetry of Q, (1) gives the Frobenius bound
    || Q[M minus B0, M] ||_F^2 <= 2(D+1)+368D = 370D+2.  (2)

### 2. Bounded nonheavy rows of the supported compression

Let U0 be the coordinate set consisting of Z among the old vertices, together with all m new vertices. Let P0 be the coordinate projection onto U0 and P_B the coordinate projection onto the NEW vertices indexed by B0. The image of Delta is contained in U0, by its displayed congruence. In the compression of B to U0 the blocks are
    [[A[Z,Z], R[:,Z]^T], [R[:,Z], Q]].

Put A_Z=A[Z,Z] and R_Z=R[:,Z]. Since the original graph is C4-free, every offdiagonal entry of A_Z^2 is at most one. Its diagonal entries are at most D-1. Thus its maximum row sum is at most 5D-2, since |Z|<=4D. For the symmetric A_Z this implies ||A_Z||^2<=5D. For R_Z, its row sums are at most D-2 and its column sums at most 2, so ||R_Z||^2<=2D (by weighted Cauchy-Schwarz, or the 1/infinity norm inequality).

For x=(u,v) in the compressed coordinate space, take the squared norm of the old Z outputs plus the new nonheavy outputs. Cauchy-Schwarz and (2) give
    ||(P0-P_B) B P0 x||^2
       <= (sqrt(5D)||u||+sqrt(2D)||v||)^2
          + (sqrt(2D)||u||+sqrt(370D+2)||v||)^2
       <= (379D+2)(||u||^2+||v||^2)
       <= 400D ||x||^2.
Hence
    ||(P0-P_B) B P0|| <= 20 sqrt(D).                 (3)

The compression discards old vertices outside Z only for this norm bound; it does not discard them from the trace or from the exact spectrum.

### 3. Separate the trace on the exceptional invariant subspace

Let P be the orthogonal projection onto im(Delta). Since Delta=B^2-DI-J and BJ=JB, B commutes with Delta and with P. Also Delta 1=0, since B1=(D+1)1 and the full matrix order is N'=D^2+D+1. Thus im(Delta) is orthogonal to constants and has dimension four.

The complementary subspace ker(Delta) intersect 1^perp is defined over Q, is B-invariant, and B^2=D I there. Since D is nonsquare, its rational characteristic polynomial has equal multiplicities of sqrt(D) and -sqrt(D), by the irreducibility of t^2-D. Its trace is zero. Consequently, writing T_exc=tr(PB),
    tr(B)=D+1+T_exc.                                (4)

Choose a real orthonormal eigenbasis v_1,...,v_4 of B on im(Delta), with eigenvalues lambda_j. Each v_j is supported on U0. Projecting B v_j=lambda_j v_j onto U0 minus the heavy new coordinates and applying (3) gives
    |lambda_j| ||(I-P_B)v_j|| <= 20 sqrt(D).
Multiplying by the norm, at most one, and summing yields
    tr((I-P_B) P B P)
      = sum_j lambda_j ||(I-P_B)v_j||^2
      >= -80 sqrt(D).                              (5)

On the complementary subspace, the constant direction has eigenvalue D+1 and all other directions have eigenvalues of absolute value sqrt(D). For the b=|B0|<=6 heavy new coordinate vectors e_i, therefore
    tr(P_B (I-P) B (I-P))
      <= b sqrt(D) + b(D+1)/N'
      <= 6 sqrt(D)+6(D+1)/(D^2+D+1).               (6)
Here each coordinate has constant projection squared 1/N'; the bound allows the full remaining unit mass to have eigenvalue sqrt(D). No assumption that a heavy coordinate vector itself is an eigenvector is made.

Since P commutes with B, the cross terms vanish in the decomposition by P and I-P. Also tr(P_B B)=tr Q[B0,B0]. Subtracting the exact two trace decompositions and using (5),(6) proves
    T_exc >= tr Q[B0,B0] - 86 sqrt(D)
                                  - 6(D+1)/(D^2+D+1). (7)

### 4. The contradiction

All original diagonal entries of B vanish. For every middle label i the Q diagonal is 1-u_i, where u_i counts unmatched original neighbors of i. Its original degree is the odd integer D, and its original neighborhood is a matching plus unmatched vertices, so u_i is positive odd. Hence every Q diagonal entry is nonpositive. In particular tr Q[M minus B0,M minus B0]<=0.

Combining (4) and (7),
    0 >= tr Q[M minus B0,M minus B0]
       = D+1+T_exc-tr Q[B0,B0]
       >= D+1-86 sqrt(D)-6(D+1)/(D^2+D+1).
For D>=7396=86^2, D>=86 sqrt(D), and 6(D+1)/(D^2+D+1)<1. The last expression is strictly positive, contradiction. This excludes rank four without assuming the signed completion Q is nonnegative or that a plane exists.

The preceding inertia theorem already excludes rank below four at every admissible D. Thus rank(E_C)>=5 and XE_C=0 gives nullity(X)>=5 for all saturated high-mean witnesses at these odd nonsquare orders. The theorem does NOT exclude rank >=5, square D, nonsaturated witnesses, regular witnesses, or the unrestricted minimum-degree Ramsey root.

## Exact control extension and limitation

The rank-four partial incidence family in odd_square_rank_four.md is not contradicted by this theorem, since it does not provide the original S and the coupled Q square and trace. Its label incidence R and C-C leave can actually be completed to their EXACT required row and column degrees: for n odd >=3, use all unordered pairs of the 4n middle labels except a 2-factor consisting of the triangle on the three centers and a cycle on the remaining labels. All 9n existing supported pairs occur in this graph. Append the unused pairs as zero-defect columns. Then C has (4n)(4n-3)/2=Da-1 columns, every R row has D-2 ones, and all column labels remain distinct. For distinct low vertices put L_cd=|R_c intersect R_d|-E_cd. This is binary with row sum 2(D-3), by balanced E and exact label degrees. The deterministic audit checked seven such full-R/full-low-leave controls up to D=131; the supported part of X has exact high incidences and pair codegrees. The missing full original A,S and Q remain decisive.

For each fixed offset c the odd nonsquare square orders here are admissible in the H2 band for appropriate minimum degree D-c-1, when the parity of that minimum degree is compatible. This is only a conditional obstruction inside the saturated family, not universal nonexistence at those orders.
