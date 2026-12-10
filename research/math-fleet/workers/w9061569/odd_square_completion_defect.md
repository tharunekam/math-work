# Mandatory signed completion defect at high-mean odd-square saturation

W9061569 G23, continuation of odd_square_high.md and odd_square_polarity_boundary.md. This is a necessary condition on actual graphs, not an assumption that a polarity completion exists. No root solution or external novelty claim.

Let D=2a+1>=3 be odd. Suppose a simple C4-free graph of order N=D^2 has average degree at least D and exactly h0=D(D-1)/2 vertices H of degree >=D+1. By the previous exact saturation theorem, its degrees are D+1 on H, D on M of size m=D+1, and D-1 on C of size h0-1. Write A for adjacency and L for the hollow zero-codegree leave. We use the W103 rounded-cut attribution inherited by that saturation theorem. Let t=A1_H and T={v:t_v=a+1}, U=V-T.

## 1. Exact rectangular completion data

We have t=a1+1_T, A1_M=2 1_U, L1=(D-2)(D+1-g), L[H,*]=0, L[M,M]=0. From A^2 1_H=h0 1+D1_H, one obtains A1_T=a(1-1_M)+1_H. Hence each C vertex has a neighbors in U, each H vertex a+1, and each M vertex D. Apply A to A1_M=2 1_U and compare with A^2=J+diag(g-1)-L. It follows that every C vertex has precisely two leave neighbors in M. Each M has D-2 leave neighbors, all in C.

Set R=L[M,C], S=A[M,C], X=A[H,C]. In particular R has binary column sums 2 and row sums D-2. Introduce a rectangular binary matrix K with columns indexed by M and old rows indexed by V, with blocks K_H=0, K_M=I, K_C=R^T. Define

    E=A^2+KK^T-D I_N-J_N.

Its only possibly nonzero block is E_C=R^T R-2I-L[C,C]. It is symmetric, integral, hollow, with entries in {-1,0,1,2}. Its row sums vanish: both R^T R-2I and L[C,C] have row sum 2(D-3). Also K1=s=(D+1)1-g and A s=2g-(D+1)1 by the preceding saturation identities. A negative entry E_ij=-1 means L_ij=1 and the two R-labels (the two M-leave neighbors of each C vertex) are disjoint. A positive entry means the labels intersect.

Let F0=J_{N,m}-AK. Since [A,J]=1 s^T-s1^T and E is supported on C, exact commutation gives

    AE-EA = -F0 K^T+K F0^T.

Read the M,M block to obtain symmetry of Q=(F0)_M=J_m-A[M,M]-S R^T. Read H,M to get (F0)_H=0. Read H,C to obtain X E_C=0. Read C,M to get (F0)_C-R^T Q=E_C S^T. Therefore, with F=F0-KQ, F_H=F_M=0 and F_C=E_C S^T. Moreover F0 1=2s, so Q1=2 and F1=0.

For the symmetric integer matrix B=[[A,K],[K^T,Q]] of order D^2+D+1, B1=(D+1)1. Its square is D I+J+Delta, with blocks Delta_old,old=E, Delta_old,new=-F, Delta_new,new=G=Q^2+K^T K-D I_m-J_m. Since B commutes with its square and with J, reading the M,new block of B Delta=Delta B gives G=S E_C S^T. Thus the entire completed defect is the congruence

    Delta = W E_C W^T,

where W has row blocks W_H=W_M=0, W_C=I, W_new=-S. In particular rank Delta=rank E_C. These identities are exact even if some entries of Q are negative.

## 2. A nonzero completion defect is compulsory

If E_C=0 then Delta=0. The diagonal of K^TK is D-1, hence every row of Q has sum of squares 2 and sum 2. An integer q has q(q-1)>=0; summing shows that every entry is binary. For a middle vertex v, Q_vv=1-u_v where u_v=sum_c A_vc L_vc. This u_v is exactly the number of unmatched neighbors in the induced original neighborhood of v: C4-freeness makes that induced graph a matching, and H and M have no leave incidence to v. Since g_v=D is odd, u_v is positive odd. Thus the binary Q diagonal is zero. B would now be a hollow symmetric binary regular matrix with B^2=D I+J. Its eigenvalues are D+1 on constants and +/-sqrt(D) on their orthogonal complement. Trace zero would imply D+1 is an integer multiple of sqrt(D). If D is nonsquare this is impossible by irrationality; if D is square and D>1, sqrt(D) does not divide D+1. Contradiction.

In particular E_C is nonzero, has rank at least 2 (a nonzero off-diagonal entry gives a nonzero 2-by-2 principal minor), and X E_C=0 forces

    rank X <= |C|-2.

This excludes the saturated high-mean candidate whenever its actual high-to-low incidence matrix has full column rank or nullity one, without assuming an external polarity embedding.

## 3. Linear support gap with a label constraint

Let Z be the set of nonzero rows of E_C, s0=|Z|. Write N_i={j:E_ij=-1} and P_i={j:E_ij>0}. They are subsets of Z, exclude i, and both are nonempty because every row sums to zero. All columns of X have at least a ones; any two distinct columns have inner product at most one by C4-freeness.

For a nonzero row i, choose u in P_i. Every high neighbor of u must see some negative vertex v in N_i, because X E_C=0 and the term contributed by u is positive. Each such v covers at most one of the high neighbors of u. Thus |N_i|>=a. Choosing a negative vertex instead proves |P_i|>=a. In particular s0>=2a+1=D. Write r=s0-D>=0. Then |N_i|,|P_i|<=a+r and there are at most r zero positions in row i within Z other than i itself.

For a positive edge iu (u in P_i), the same covering argument finds at least a distinct vertices v in N_i with a common high neighbor with u. Such v cannot lie in N_u, since their original codegree with u is one, hence their leave entry is zero and E_uv>=0. It follows that

    |N_i intersect N_u| <= |N_i|-a <= r.                (1)

For a middle label b, define Z_b={i in Z:R_bi=1}. No negative pair lies within Z_b. Let z=|Z_b|. If there is a positive pair i,u in Z_b, both negative neighborhoods are in Z minus Z_b, each of size at least a, so their intersection has size at least 2a-(s0-z)=z-1-r. By (1), z<=2r+1. If there is no positive pair, every row within Z_b has z-1 zero positions, so z<=r+1, which implies the same bound. Thus every label has at most 2r+1 occurrences among supported rows.

Each supported vertex i has two labels, and every positive neighbor shares one of the two. Consequently |P_i|<=4r, while |P_i|>=a. We obtain the strict quantitative bound

    |Z| >= D + ceil(a/4) = D + ceil((D-1)/8).

The ordered negative mass p_- = sum_ij max(-E_ij,0) satisfies p_- >= a |Z|; by row balance it equals the ordered positive mass. If an entry E_iu=2 exists, the covering of each high neighbor of u requires at least two distinct negative vertices (negative entries are -1), so |N_i|>=2a and |Z|>=3a+1. In the range |Z|<3a+1 all nonzero entries are therefore +/-1.

For D=3 this directly contradicts |C|=2; at larger D the support bound and rank condition are restrictions on actual saturated high-mean witnesses, not an unconditional contradiction. No full high-mean equality witness is assumed to exist. The unrestricted minimum-degree root, lower-average saturation and unsaturated degree histograms remain open.
