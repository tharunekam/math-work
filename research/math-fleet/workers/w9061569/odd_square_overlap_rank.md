# Common-label overlap rank bound and cubic rank growth

W9061569 G23. Continuation of odd_square_rank_growth.md and odd_square_completion_defect.md, preserving W103's rounded-cut attribution. This concerns actual saturated high-mean odd-square witnesses; it does not solve the unrestricted Ramsey root.

## Theorem
Let D>=5 be odd and nonsquare, and let G be C4-free on D^2 vertices with mean at least D and exactly D(D-1)/2 vertices of degree at least D+1. Use the extracted signed completion E=E_C, original high-to-low block X, middle-to-low blocks R=L[M,C] and S=A[M,C], and signed completion B from the preceding notes. Put r=rank(E), w=min(n_+(E),n_-(E)), Z=supp(E) (nonzero rows), s=|Z|. Then

    D < 36 r^3,             D < 81 r^2 w,
    r even,                 nullity(X)>=r.

In particular r>(D/36)^(1/3), improving the previous D^(1/6)/12 bound. If one inertia index is bounded above by w0, then r>sqrt(D/(81w0)). The latter does not assume that the other inertia index is bounded.

## 1. New unconditional overlap-rank lemma

Let V be a set of k>=2 distinct supported or unsupported low vertices all adjacent in the original graph to one middle vertex i and all carrying a common middle leave label b. Every column of R has exactly two distinct labels. Because the vertices in V share an original neighbor, L[V,V]=0. Partition V by the second leave label (other than b), into groups of sizes d_1,...,d_g. Then

    E[V,V] = J_k + diag(J_{d_1},...,J_{d_g}) - 2 I_k.

The formula includes the diagonal and remains valid if R has repeated columns. For y in its kernel, writing sigma=sum y_v, sigma_j=sum_{v in group j} y_v, the coordinate equation is 2y_v=sigma+sigma_j. Hence y is constant, say alpha_j, within each group, and

    (2-d_j) alpha_j = sigma.

If no group has size two, the kernel injects into the one-dimensional sigma coordinate, so its dimension is at most one. If z>=1 groups have size two, sigma=0, all other alpha_j vanish, and the size-two coefficients satisfy sum alpha_j=0. The kernel dimension is exactly z-1. In either case the nullity is at most k/2, because k>=2 and 2z<=k. Thus rank(E[V,V])>=k/2. Principal submatrix rank never exceeds r. The case k=1 needs no rank inequality since the preceding inertia theorem gives r>=4.

With k_ib=(SR^T)_ib, this shows EVERY overlap satisfies k_ib<=2r. No threshold or heavy-label cover is needed. This is stronger than treating k_ib as a general label count; it uses a shared ORIGINAL neighbor to eliminate L in the principal matrix.

## 2. Exact all-new-row square bound

Recall Q=J-A[M,M]-SR^T, B=[[A,K],[K^T,Q]], B1=(D+1)1, B^2=DI+J+Delta, Delta=W E W^T. The preceding exact repeated-overlap identity gives

    G_ii=(S E S^T)_ii=sum_b k_ib(k_ib-1),
    (Q^2)_ii=2+G_ii.

For k_ib>=2 each contributing low vertex belongs to Z, by taking another contributor, which shares both its original neighbor and its leave label. Thus the total repeated-overlap mass is at most 4s: each supported c has at most two S incidences and exactly two R incidences. The new uniform k_ib<=2r yields

    sum_i G_ii <=4(2r-1)s,
    ||[R[:,Z],Q]||_F^2 <= (8r-2)s+2(D+1).

This uses Q symmetry and ||R[:,Z]||_F^2=2s. The old local support theorem gives s<=4wD<=2rD.

## 3. Trace obstruction without heavy coordinates

Let P project onto im Delta. Its rank is r; it commutes with B, and its range is supported on Z old coordinates plus all D+1 new coordinates. For odd nonsquare D, the rational B-invariant space ker Delta intersect 1^perp has B^2=D I, trace zero and even dimension. Therefore r is even and

    tr B=D+1+tr(BP).

All original diagonal entries vanish and Q_ii=1-u_i<=0 (u_i counts unmatched neighbors at an odd-degree middle vertex). Thus tr B<=0.

As in odd_square_rank_growth.md, the supported compression's old row block [A[Z,Z],R[:,Z]^T] has operator norm at most sqrt(s+3D): C4-freeness bounds ||A[Z,Z]||^2 by s+D, and the R row/column sums give ||R[:,Z]||^2<=2D. Summing over an orthonormal eigenbasis of B on im Delta bounds the old trace magnitude by

    a = r sqrt(s+3D).

For the ENTIRE new row block, Frobenius Cauchy-Schwarz against P (||P||_F^2=r) now gives the bound

    b = sqrt(r[(8r-2)s+2(D+1)]).

There is no heavy-coordinate trace subtraction. Hence the necessary inequality is

    D+1 <= a+b.                                              (1)

For r>=2, s<=2rD gives a^2<=4r^3 D and b^2<=16r^3 D (use 2(D+1)<=4rD). Weighted Cauchy, or (2a-b)^2>=0, gives (a+b)^2<=36r^3 D. Since D^2<(D+1)^2, divide by positive D to get D<36r^3.

Alternatively s<=4wD and w>=1 give a^2<=9r^2 w D, and b^2<=36r^2 w D (in fact <=32r^2 w D). Apply the same squared inequality with these budgets to get D<81r^2 w. XE=0 was already established in the completion extraction, yielding the nullity bound.

## Scope
The exponent improvement comes from the local common-label principal rank lemma, rather than a refined choice of cutoff. No high-mean saturated witness is asserted to exist. This leaves growing-rank defects, square D, unsaturated and low-average profiles, and the unrestricted minimum-degree problem open. The scalar and coordinate Lean auxiliary statements are separate from a fully formal graph/matrix extraction. No external novelty claim.
