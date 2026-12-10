# G23: exact defect gap and rank-two trade rigidity

**Theorem.** Let B be symmetric binary of order n=d²-d+1 with every row sum d. Put E=B²-(d-1)I-J and p=sum_ij max(E_ij,0). Let t=ceil(sqrt(d)) and suppose d>=4096t. If E!=0 and 8p<=33d, then there are distinct j,k and alpha in {-1,1} such that, with u=e_j-e_k, B0=B-alpha*u*u^T is symmetric binary regular and B0²=(d-1)I+J. Moreover p=4d-8. Consequently every nonzero defect has p>=4d-8, and if no projective plane of order d-1 exists then 8p>33d.

## Proof

E is symmetric, hollow, has zero row sums, and commutes with B. Let S be its nonzero row support, m=|S|, p_i=sum_j max(E_ij,0), r_i=sum_{k in S} B_ik. Each supported row has p_i>=1. As in support_gap.md, an exterior row cannot have r_i=1 (BE vanishes there), and

    Delta=m(m-d)=sum_{i in S}(r_i-1)^2+sum_{i outside S}r_i(r_i-2)>=0.

Thus d<=m<=p. For any E_ij!=0 define C_j(i)={k:E_kj E_ij<0}. Every exterior B-neighbor x of i hits C_j(i), since (BE)_xj=0 and B_xi=1. Therefore

    d-r_i <= sum_{k in C_j(i)}(B²)_ik <= |C_j(i)|+p_i.

In particular |C_j(i)|>=d-r_i-p_i, and |C_j(i)|<=p_j, by symmetry and zero row sum.

Call a supported row clean if r_i<=4t and p_i<=4t. Since p<=33d/8, Delta<=p(p-d)<=825d²/64. The number a of rows with r_i>4t satisfies a(4t)^2<=Delta, hence a<=825d/1024<13d/16. The number b with p_i>4t satisfies b(4t+1)<=p, hence b<=33t/32<2t, using d<=t². The number of nonclean rows is at most a+b<d-8t. There is a clean row i since m>=d. For each nonzero E_ij, the opposite-sign set in column j has at least d-8t elements and contains a clean row. Applying the bound to that clean row shows both signs in column j have at least d-8t elements. Thus m>=2d-16t. Choose a positive and a negative error column j,k in row i; then p_j,p_k>=d-8t. Write H={j,k}.

The remaining supported rows each have mass at least one, so

    m<=p-p_j-p_k+2<=(17/8)d+16t+2<=(273/128)d,
    p_l<=p-p_j-p_k-(m-3)<=d/8+32t+3   (l in S outside H).

Hence Delta<=39585 d²/16384. Call a supported row outside H anomalous if it has a nonzero E-entry outside H, and let X be the set of anomalous rows. Each i in X has an error neighbor l outside H. The opposite-sign capacity implies d-r_i<=p_i+p_l, so

    r_i-1 >= 3d/4-64t-7 >= 23d/32.

Five such rows would contribute at least 2645 d²/1024>39585 d²/16384 to Delta. Thus |X|<=4. Define L=S outside (H union X), which has at least 2d-16t-6 elements and is nonempty. Each row in L has exactly the two nonzero entries E_ij=a_i, E_ik=-a_i. In rows j,k, the combined positive mass is half their combined absolute mass, hence at least |L|+|E_jk|. The total mass is therefore at least 2|L|+|X|+|E_jk|. In particular

    |E_jk| <= p-2|L| <= d/8+32t+12.

Using any light column i in L, the exterior commutator equation gives B_xj=B_xk for every x outside S. The common exterior neighborhood of j,k has size at most (B²)_jk=1+E_jk, hence

    r_j-1,r_k-1 >= 7d/8-32t-14 >=27d/32.

If X is nonempty, symmetry and the hollow diagonal give at least two anomalous rows. Together with j,k these contribute at least 2516 d²/1024>39585 d²/16384 to Delta, impossible. Thus X is empty.

All error rows outside H have support only in H. The two heavy row sums now give E_jk=0 and sum a_i=0. Extend a by zero on H and outside S. With u=e_j-e_k,

    E=u*a^T+a*u^T, Eu=2a, Ea=||a||²u.

The nonzero vectors u,a have disjoint support, and the range of E is their two-dimensional span. Commutation makes it B-invariant. Write Bu=alpha*u+beta*a. From B(Eu)=E(Bu), Ba=alpha*a+(beta||a||²/2)u. Applying B² to u and comparing with ((d-1)I+J+E)u gives alpha*beta=1 and alpha²+beta²||a||²/2=d-1. At coordinate j, alpha=B_jj-B_jk is -1,0, or 1; thus alpha=beta=+1 or -1. At light coordinates, Bu_i=alpha*a_i is a difference of two binary entries, so each |a_i|=1. Hence |L|=||a||²=2d-4 and p=2|L|=4d-8.

The k-coordinate of Bu also implies B_kk=B_jj. If alpha=1 the j,k block has both loops and no edge; if alpha=-1 it has the edge and no loops. Thus B0=B-alpha*uu^T toggles just that block and is symmetric binary regular. Expanding its square with Bu=alpha(u+a) and u^Tu=2 cancels E exactly. This proves the theorem.

The bound is attained at arbitrarily large prime-power orders by toggling the two absolute-point loops of a symmetric projective-plane polarity incidence matrix (as in the preceding asymptotic theorem). At non-plane orders the strict strengthened gap follows because any small nonzero error would give an exact projective plane, as would E=0.

## Scope and evidence

For the exact completion graph geometry of the previous checkpoint, p<=20 C4(F). At even non-plane q satisfying q+1>=4096 ceil(sqrt(q+1)), this yields 160 C4(F)>33(q+1). It does NOT yet quantify the graph extraction for growing excess or prove the full Ramsey conjecture. External novelty has not been exhaustively searched. The exact audit tests 87 actual small polarity and switched matrices, both trade directions (30 each), 1000 rank-two support entries, and 100000 integer threshold endpoint checks. It is a regression of the algebra and constants, not an enumeration at the large theorem threshold. The full matrix argument is mathematical; auxiliary scalar declarations have a separate strict Lean verdict.
