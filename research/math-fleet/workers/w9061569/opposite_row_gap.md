# Opposite-row mass and unit-neighbor rigidity (G23)

Continuation of support_gap.md and fixed_excess_completion.md. This is a new finite obstruction for actual completed binary matrices; no universal H2 Ramsey nonexistence or full graph-level Lean proof is claimed.

## Theorem

Let B be symmetric binary of order n=d^2-d+1 with every row sum d. Let E=B^2-(d-1)I-J, S the nonzero rows, m=|S|, and p=sum_{i,j} max(E_ij,0) (ordered positive mass). Assume E is nonzero.

Then m>=4, 4d<=3m (strict if m>4), m<=p, and

    4d <= m+p+4,
    p >= 2d for d>=4,
    3p >= 8d-16 for d>=54.

The last bound has leading coefficient 8/3 rather than 1 in support_gap.md. It is not claimed sharp for growing d. The small d=3 equality p=m=4 is attainable (see audit).

## 1. Opposite-row classes and the incidence ledger

E is symmetric with zero diagonal and row sum zero, and BE=EB. For each supported row put p_i=sum_j (E_ij)_+. Then p_i>=1, p>=m, and p is even by symmetry and the zero diagonal. A symmetric hollow zero-row-sum matrix on at most three supported indices is zero, by solving the at most three off-diagonal variables. Thus m>=4.

Put r_x=sum_{i in S} B_xi. The outside row equation (BE)_x=0 shows r_x != 1 for x outside S. If r_x=2 and the supported neighbors are i,j, it shows E_i=-E_j; in particular E_ij=0. Each such unordered pair can occur for at most one exterior x, since (B^2)_ij=1+E_ij=1.

Partition S by equality of the nonzero row up to sign, and let g be the largest class size. In a class of size h=a+b, the number of opposite pairs is a*b<=h^2/4. Let T be the number of exterior vertices with r_x=2. Thus 4T<=sum h^2<=mg. Moreover all entries within a class vanish by the zero diagonal. For any class, two distinct outside indices k,l have nonzero entries in its representative row (one positive and one negative). By symmetry each of E_k,E_l has absolute mass at least h on that class, so p_k+p_l>=h. Therefore

    g <= m-2,
    g <= p-m+2.

There is a stronger surplus count. Let H={i in S:p_i>=2}, h0=|H|. The sum of max(p_i-2,0) over S is p-m-h0. The two indices k,l for a largest class contribute at least p_k+p_l-4>=g-4. Consequently

    h0 <= p-m-g+4.                                      (1)

The old support gap identity is exact:

    Delta=m(m-d)=sum_{x in S}(r_x-1)^2+sum_{x outside S}r_x(r_x-2).

Indeed sum r_x=dm and sum r_x(r_x-1)=m(m-1) by summing off-diagonal Gram entries on S x S; total E on S x S vanishes. Every term in Delta is nonnegative. For internal x, r_x<=1+(r_x-1)^2 by integrality. For outside x with r_x>=3, r_x<=r_x(r_x-2). Outside r_x=0 contributes zero and r_x=2 contributes two to the degree sum but zero to Delta. Summing yields

    dm <= m+Delta+2T.

Multiply by two, substitute Delta, and use 4T<=mg. Since m>0,

    4d <= 2m+g+2 <= m+p+4 <= 2p+4.                      (2)

Using g<=m-2 gives 4d<=3m. For strictness, sum h^2 <= (m-2)^2+4: if g<=m/2, use sum h^2<=m^2/2<= (m-2)^2+4; otherwise use g^2+(m-g)^2 <= (m-2)^2+4, since m/2<=g<=m-2. Therefore 4dm<=3m^2-2m+8, strictly less than 3m^2 if m>4.

## 2. Equality at p=2d-2

Suppose p=2d-2. Equality in (2) forces m=p, g=2, 2T=m. Every class has exactly two opposite rows, since all class sizes are at most two and every vertex is used in an opposite pair. Every supported row has p_i=1, hence exactly two nonzero entries +1,-1.

The two nonzero columns of a row must themselves form one of the opposite pairs (symmetry). Two distinct row pairs cannot have the same support pair, since each column has exactly two nonzero entries. Thus the row support sets of different pairs are disjoint. An exterior zero sum of selected rows must select both or neither from every pair. In particular r_x is even outside S.

Equality in the degree ledger forces r_x in {1,2} inside S and r_x in {0,2,3} outside S. The exterior parity rules out three. Each supported i has at most one exterior neighbor, since it has exactly one opposite partner and their common-neighbor count equals one. Hence d<=3. Because p is even and p>=2d-2, for d>=4 we obtain p>=2d.

## 3. Unit-neighbor concentration and the 8/3 bound

Call a row unit if p_i=1. Let a count the unit rows having a unit E-neighbor (an index j with E_ij nonzero and p_j=1). Let b count the other unit rows. Then a+b+h0=m. Each bad unit row has two nonzero incidences of absolute value one, both to H. The total absolute mass of the heavy rows is 2(p-m+h0), so b<=p-m+h0. Combining with (1) and (2),

    a >= 2m-p-2h0 >= 4m-3p+2g-8 >= 8d-3p-12.          (3)

For each good unit row i choose a unit E-neighbor j. The j-column of E has precisely two nonzero entries, at i and k, with opposite signs. For any x outside S, the commutation equation (BE)_xj=0 implies B_xi=B_xk. Hence every exterior B-neighbor of i is a common B-neighbor of i and k. Their number is at most 1+E_ik<=2, since i is unit and k!=i. Thus r_i>=d-2. For d>=3,

    Delta >= a(d-3)^2 >= (8d-3p-12)(d-3)^2.            (4)

If d>=54 and 3p<8d-16, integrality forces a>=5. Also m<=p implies 3m<8d and 3(m-d)<5d, so 9m(m-d)<=40d^2. But (4) gives 9Delta>=45(d-3)^2>40d^2, because the difference equals 5d(d-54)+405. Contradiction.

## 4. Finite consequence for the G23 completion geometry

Let F be an actual simple graph on q^2+q+1 vertices, q even, with an independent low-degree set Q of q+1 vertices of degree q and all other vertices of degree q+1. Assume a high vertex v has neighborhood Q, and each other high vertex has exactly one neighbor in Q. Let C4(F) count ordinary unordered four-cycles.

With c_xy original codegrees, P0=sum_{x!=y}(c_xy-1)_+<=4 C4(F). Add loops on Q to obtain symmetric regular binary B. For L the zero-codegree leave, its degree on Q equals q+p_x, and on the high set equals d_Q(x)+p_x, where p_x=sum_{y!=x}(c_xy-1)_+. Since all Q pairs share v and have no leave edge, counting cross-incidences yields 2e_L(high,high)=P_high-P_low. Let K count high vertices other than v whose unique low neighbor is not a leave neighbor. Such a vertex either has p_x>0 or an incident high-high leave edge: otherwise its odd neighborhood is a matching plus isolated vertices with an isolated vertex, which would have to be its low neighbor. Consequently K<=P_high+2e_L(high,high)<=2P0. The nucleus has no extra loop-induced positive defect (Q independent). Exactly p=P0+2K<=5P0<=20 C4(F).

If q>=54 is even and no plane of order q exists, B cannot satisfy E=0. Applying the new finite gap with d=q+1 gives

    C4(F) >= (2/15)(q-1).

This is a quantitative growing-defect consequence for the stated exact completion geometry, not a proof that an unrestricted C4-free minimum-degree witness admits that geometry. It strengthens the completion tolerance without quantifying the earlier asymptotic unit-class extraction.

## Verification and limitations

The exact Python audit instruments the existing fixed-excess matrix generator and adds large prime-order polarity and degree-preserving switch controls at d=54,60. It completed with 34,410 nonzero matrix controls, 219,555 opposite-class checks, 11,592 external two-row incidences, 128,582 unit rows and 2,520 tight small cases. The large-parameter bound is checked on four actual matrices, not merely scalar parameters. The repeat of the full enlarged audit timed out after the first successful execution; the smaller audit had previously replayed byte-identically. No exhaustive large-order enumeration, external novelty claim or canonical prize solution. The new Lean module formalizes the scalar ledger implications; inspect actual compiler verdict before claiming acceptance. Preserve the W103 dependency and existing queue.
