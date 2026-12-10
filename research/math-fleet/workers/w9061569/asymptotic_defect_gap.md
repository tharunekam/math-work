# Asymptotically sharp finite defect gap (G23)

Continuation of opposite_row_gap.md and support_gap.md. The 8/3 lower coefficient from the preceding milestone is improved to the sharp leading coefficient 4. This is an actual symmetric binary matrix theorem, not an unrestricted H2 graph theorem.

## Theorem

Let B be symmetric binary of order n=d^2-d+1 and row sum d. Put E=B^2-(d-1)I-J. If E is nonzero, let S be its nonzero row support, m=|S|, p_i=sum_j max(E_ij,0), p=sum_i p_i, and r_i=sum_{k in S} B_ik.

For d>=1600, put t=ceil(sqrt(d)). Then

    p >= 4d-32t-2.

In particular for every sequence of such matrices with d tending to infinity and nonzero error, liminf p/d >= 4. There are actual matrices at arbitrarily large d with p=4d-8, so the leading coefficient 4 is best possible. The additive gap between the lower and upper examples is not settled.

## 1. Opposite-sign neighbor capacity

The exact error identities are E=E^T, diag E=0, E1=0, BE=EB. Thus p_i>=1 on S, m<=p, and for x outside S, (BE)_x=0. Fix i in S and j with E_ij != 0. Let C_j(i)={k:E_kj E_ij<0}. Every exterior B-neighbor x of i has a B-neighbor in C_j(i): otherwise all the selected entries in the j-column have the sign of E_ij or are zero, with E_ij itself nonzero, contradicting (BE)_xj=0.

Since k in C_j(i) is distinct from i, the actual common B-neighbor count is 1+E_ik. Hence the union bound gives

    d-r_i <= sum_{k in C_j(i)} (B^2)_ik
          <= |C_j(i)|+p_i,
    |C_j(i)| >= d-r_i-p_i.                              (1)

This bound counts the number of distinct opposite-sign indices, not just their signed mass.

## 2. Clean row extraction

Assume p<4d, since otherwise the conclusion holds. The exact old support identity gives

    Delta=m(m-d)=sum_{i in S}(r_i-1)^2
                 +sum_{x outside S}r_x(r_x-2).

All terms are nonnegative because the commutator rules out exterior r_x=1. Consequently d<=m<=p<4d and Delta<=12d^2.

Set k=4t. Call a supported row clean if r_i<=k and p_i<=k. Let a count those with r_i>k and b those with p_i>k, permitting overlap. Then a*k^2<=Delta<=12d^2 and b*(k+1)<=p<4d. Since d<=t^2,

    a <= 3d/4,   b <= t.

As t>=40 and (t-1)^2<d, we have d>36t. Thus

    |nonclean rows| <= a+b <= 3d/4+t < d-8t=d-2k.      (2)

There is at least one clean row i because m>=d. For every j with E_ij !=0, (1) implies that the opposite-sign set has at least d-2k members. By (2) it contains a clean row i'. Apply (1) again with i',j: its opposite-sign set is the original sign set, also of size at least d-2k. The two sets are disjoint, so

    m >= 2(d-2k).

Choose distinct columns j+,j- where the clean nonzero zero-sum row i has respectively positive and negative entries. In either such column the opposite-sign set has size at least d-2k. By symmetry and zero row sums, either sign's absolute mass is p_j. Hence p_j+,p_j- >= d-2k. Every other supported row has positive mass at least one. Therefore

    p >= m-2+p_j+ + p_j- >= 4d-8k-2 = 4d-32t-2.

## 3. Sharp leading coefficient by an actual rank-one loop trade

Let B0 be a symmetric projective-plane polarity incidence matrix with row sum d and B0^2=(d-1)I+J. Take two distinct absolute points i,j with B0_ii=B0_jj=1 and B0_ij=0. Set u=e_i-e_j and B1=B0-u*u^T. This deletes the two loops and adds the two symmetric off-diagonal entries, preserving binary symmetry and every row sum.

Write w=B0*u and z=w-u. The i,j coordinates of w equal those of u. Outside i,j, z has exactly d-2 entries +1 and d-2 entries -1, since the two B0 neighborhoods have size d and intersect in exactly one point. The exact expansion gives

    E1=B1^2-(d-1)I-J
      = -w*u^T-u*w^T+2u*u^T
      = -z*u^T-u*z^T.

The supports of z and u are disjoint. Thus for d>=3, m=2d-2 and p=4d-8. Such B0 exist for arbitrarily large d (e.g. orthogonal polarity planes of prime order, where distinct absolute points are not adjacent). The leading coefficient 4 is attained asymptotically.

The audit checks the full matrices for q=4,8,16; for q=1601,2003,10007 it constructs the exact two affected projective line neighborhoods using prime-field arithmetic, without materializing the millions of unchanged rows. The original B0 identity at prime orders follows directly because each nonzero linear form has a projective line of q+1 points, and two distinct lines meet in one projective point.

## 4. Consequence and scope

For the exact completion geometry of opposite_row_gap.md section 4, p<=20 C4(F). If q>=1599 is even and there is no projective plane of order q, then d=q+1>=1600 and E!=0. Consequently

    20 C4(F) >= 4q+2-32 ceil(sqrt(q+1)).

This improves the leading necessary cycle count from (2/15)q to q/5 in that geometry. It does not prove that arbitrary growing-excess C4-free minimum-degree graphs have the completion geometry, and does not prove the canonical Ramsey root. The sharp asymptotic theorem is mathematical; the accompanying Lean file checks the opposite-sign witness and finite union bound, clean-row scalar ledger, threshold, final mass estimate and trade algebra. Full matrix-level extraction is not claimed Lean-formalized.

Audit: 27 exact full matrix controls, 13,514 opposite-set checks, 26,032 exterior incidence witness checks, three dense loop trades, three large prime-line trades, and 98,401 scalar thresholds. Repeat output byte-identical. Preserve the earlier W103 dependency and live ownership. Comprehensive external novelty not established.
