# Low-rank cubic clique extraction and the odd-square six-eigenvalue obstruction (G26)

## Scope and theorem

This continues the *actual graph* cubic-support compression at 5997fac42f97c5ae8ad20b92e81716dca73e9585. Preserve the W103 rounded-cut attribution, the W18 centered adjacency estimate and the G16 leave-isolate geometry. The new ingredients are balanced-support separation, a rank-to-clique extraction, a negative-inertia removal of partial boundaries, and the repeated-hole three-dimensional trace obstruction.

Let G be simple and C4-free, with actual minimum degree d, adjacency A, order N=d^2+floor(d/2)+eta, eta in {0,1}. For monic integral cubic f, all roots bounded by the nonprincipal spectral bound B_* in the previous note, let r be the nonprincipal multiplicity missed by f.

**Theorem 1.** Along any unbounded sequence with r=o(sqrt(d)), eventually d is an odd square and f=X(X^2-d), not merely (X+a)(X^2-d) with an arbitrary even nonpositive a. The low-degree class contains disjoint closed-leave true-twin cores of size at least 0.8d, covering all but O((r+1)d) low vertices. Their supports are pairwise disjoint d-sets of low vertices. Every core vertex has exactly one original edge outside triangles. Each d-set has a nonempty boundary, with an odd number of original unmatched edges crossing it. The sum of boundary sizes is O((r+1)d).

**Theorem 2.** For sufficiently large d at both nearest-square bands, an irregular witness with at most six distinct adjacency eigenvalues must have a quadratic principal irreducible factor. This now holds for odd squares as well as the even/nonsquare degrees in the preceding G26 note. The remaining quadratic principal factor plus quartic nonprincipal factor, regular six-eigenvalue graphs, higher fixed offsets, and the unrestricted Ramsey root are not excluded.

All asymptotic constants below are uniform for the two bands. Theorem 2 uses bounded r; no quantitative universal threshold is extracted. The Lean files verify selected finite graph injections and scalar ledgers, not the entire spectral extraction end to end.

## 1. Exact closed-leave matrix and stronger degree balance

By the preceding G26 small-rank theorem, assume an unbounded sequence r=o(sqrt(d)). All sufficiently large d are odd squares; g_v in {d,d+1}; u_v=g_v-d, t_v=1-u_v, T={v:t_v=1}; alpha=mean u=1/2+o(1). Let Z be the high vertices with zero leave, |Z|=(1/2+o(1))N. The prior argument also gives f=(X-theta)(X^2-d), theta=-a an even nonnegative integer bounded by B_*=O(sqrt(d)). It supplies a symmetric integral residual R of rank k<=r+3 and

    E_diag=sum_v |R_vv|=O((r+1)d^(3/2))=o(N).

Set s=N-d^2=floor(d/2)+eta, Q=diag(t)+L=J+dI-A^2. This Q is symmetric binary, with diagonal t, and row sums q=Q1=s1+d t-Au, hence 0<=q_v<=s+d. These identities are exact. The earlier R simplifies to

    R=1 t^T-(A-theta I)Q.                                  (1)

For any z in Z, A^2 e_z=d e_z+1, and consequently

    Q A e_z=(d+1)1-g=t.                                    (2)

In particular every support Q_v for a low v intersects every marked neighborhood N_G(z), z in Z, exactly once. For a high v the intersection is empty. This is the isolate commutator of G16 in closed-row form.

Write b=s-alpha*d and w=A(u-alpha*1). The W18 centered estimate gives ||w||^2=O(Nd). Indeed A^2=J+diag(g-1)-L and a vector with sum zero has quadratic form at most (max(g-1+ell)) times its squared norm. At every z in Z, q_z=0 and w_z=b-alpha. Since |Z| is a positive fraction of N, b=O(sqrt(d)); thus alpha=1/2+O(d^(-1/2)). The row identity now gives

    sum_v(q_v-d t_v)^2=O(Nd).                              (3)

Let h(v)=|N_G(v) intersect Z| and z0=|Z|. Each pair of distinct members of Z has exactly one common neighbor. Thus sum h=z0(d+1), sum h^2=z0(d+z0), and

    sum (h-mean h)^2=z0*d+z0^2*(1-(d+1)^2/N)<=z0*d.

The mean is asymptotic to d/2. Therefore only O(d) vertices have h<d/4. By (2), a vertex v with h(v)>0 cannot have any high vertex in its closed-leave support: if Q_{yv}=1 for high y, choose z in Z adjacent to v and obtain (QA)_{yz}>=1 in contradiction to t_y=0.

## 2. Trace defect controls row differences

Put X=dI-A^2 and c=d-theta^2. On every eigenvalue killed by f, X has eigenvalue either 0 or c. Therefore rank(X^2-cX)<=r+1. Since Q=X+J,

    K=Q^2-cQ=X^2-cX+XJ+JX+(N-c)J,

where the extra matrix has image in span(1,X1). Consequently rank(K)<=r+3. Since ||Q||<=max q=O(d) and |c|=O(d), ||K||=O(d^2). Both |tr K|=O((r+1)d^2) and |tr QK|=O((r+1)d^3).

Binary symmetric Q has tr Q^2=sum q and tr Q=|T|. By (3) and |T|~N/2,

    c=d+O(sqrt(d)+r+1)=d+O(sqrt(d)).

In particular c>0 eventually and sum(q-c t)^2=O(Nd).

The exact ordered row-difference energy is

    E=sum_{i,j} Q_ij ||Q e_i-Q e_j||^2
     =2 sum_v q_v^2-2 tr Q^3.

Writing Hmass=sum_{v notin T} q_v, the row-square identity is

    sum q^2-c sum q
       =sum(q-c t)^2+c tr K-2c Hmass.

Since Hmass>=0 and c>0, it follows that

    E<=2 sum(q-c t)^2+2c |tr K|+2|tr QK|
     =O((r+1)d^3).                                      (4)

## 3. Balanced support separation extracts large leave cliques

For low vertices i,j and x in Q_i minus Q_j (where Q_i denotes the binary support), every z in Z adjacent to x has a unique neighbor y in Q_j, by (2), and y is not in Q_i. Different z give different y by the unique-codegree property of x,y. Thus

    |Q_j minus Q_i| >= h(x).                              (5)

In particular a row difference at any point with h>=d/4 costs at least d/4 squared Euclidean distance. The Lean balanced-support statement allows arbitrary equal marked incidence counts and proves the injection directly.

Let W={v in T:h(v)>=d/4}; |T minus W|=O(d). Partition W by equality of the closed-leave row restricted to W. Each class C is a leave clique, since Q_vv=1 on T; all vertices of C have disjoint original neighborhoods, so d|C|<=N and |C|<=d for d>=3. If distinct classes have a cross leave edge, the entire cross block is one by symmetry and restricted-row equality.

For a cross-class ordered leave edge inside W, the row difference on W has a witness x with h(x)>=d/4, so (5) and (4) bound the number of such edges by 4E/d=O((r+1)d^2). Edges from W to T minus W have total O(d^2), since max q=O(d); edges from W to the high class are impossible by (2). Hence

    sum_{v in W}(q_v-|C(v)|)=O((r+1)d^2).                 (6)

By (3) only O(d) low vertices have q_v<0.95d. A vertex with q_v>=0.95d in a class of size <0.9d contributes at least 0.05d to (6). Therefore the union U of classes of size >=0.9d covers all but O((r+1)d) low vertices. Distinct such classes have no cross leave edges, since their union would be a leave clique of size >d. Thus Q[U,U] is a direct sum of all-one blocks.

## 4. The remaining cubic root is exactly zero

Let m_v be the number of original edges at v outside triangles. The original neighborhood of any vertex induces a matching, so m_v has the parity of g_v. For v in T, (1) gives

    m_v=theta+1-R_vv.

Every unmatched original edge is a leave edge. For the U just extracted, unmatched edges from U stay in its own clique or go to B=T minus U: there are no leave edges to high vertices or between its different cliques. Within a leave clique the original graph has maximum degree one (two neighbors of a vertex would share a common neighbor). Thus

    (theta+1)|U|-E_diag <= sum_{v in U} m_v
                         <= |U|+(theta+1)|B|+E_diag.

It follows that theta(|U|-|B|)<=|B|+2E_diag. The right side is o(N), and |U|-|B|~N/2. Since theta is nonnegative integral, theta=0 for all sufficiently large members of the sequence. In particular

    f=X(X^2-d), R=1 t^T-AQ, K=Q^2-dQ, rank R,rank K<=r+3. (7)

This is stronger than the G26 preceding necessary root condition.

## 5. Negative inertia upgrades the cores to true twins

Since X=dI-A^2 is nonnegative on all the f-killed eigenvalues, n_-(X)<=r+1 (including the principal exception). Adding positive semidefinite J cannot increase negative inertia, so n_-(Q)<=r+1.

Let V0 be the space of vectors supported on U with sum zero separately in each large restricted-row class. The bilinear form of Q on V0 is identically zero because Q[U,U] is block all-one. The projected cross map P_{V0} Q|_{U^c} has rank p<=n_-(Q). For proof, take p independent projected columns and a p-dimensional dual space in V0 pairing nondegenerately with them. The restriction of the symmetric form to these 2p independent vectors has block form [[0,I],[I,D0]] after a basis change. It has p negative directions (complete the square by congruence), proving the inequality.

Choose p external columns whose projections span this cross map. In each original large class, for each selected column remove the minority bit positions (either bit in a tie). Total removals are at most the sum of the selected column degrees, O((r+1)d). All remaining vertices in any class have identical entries in these columns. Their pairwise differences belong to V0 and annihilate the selected projections, hence annihilate all external columns. They already agree on U. Their Q rows are therefore equal on the entire vertex set.

Discard classes whose remaining sizes are <0.8d; each lost at least 0.1d vertices, so this costs another O((r+1)d) vertices. Call the surviving sets cores C. For each core write S_C for its common Q support. It contains C and consists entirely of low vertices by (2), since all core vertices are in W. The S_C are pairwise disjoint: a vertex in two supports would have Q row degree at least |C|+|D|>=1.6d>max q. On one representative from each core, K=Q^2-dQ has diagonal |S_C|-d and zero off-diagonal entries, since the supports are disjoint and core-to-core leave edges absent. Thus at most r+3 cores have |S_C|!=d. Discard them at cost O((r+1)d).

The remaining cores cover |T|-O((r+1)d) low vertices. They have sizes at least 0.8d, their disjoint supports S_C have size d, and their boundaries B_C=S_C minus C have total size O((r+1)d) because all supports are disjoint and low. There are Theta(d) such cores. All pairs within S_C with at least one endpoint in C are leave pairs (apart from diagonal).

By (7), the columns R e_v for v in one core agree. Symmetry then gives the same diagonal and hence the same unmatched degree m_v at every core vertex. This degree is positive odd. Each vertex of S_C has at most one original neighbor in C, since C is a leave clique; all unmatched original neighbors of a core vertex lie in S_C. Hence |C| m_v<=d, so m_v=1. Each S_C is an odd set of low-degree (odd-degree) vertices; the sum of unmatched degrees on it is odd. The number of unmatched edges crossing S_C is consequently odd, and all their endpoints within S_C lie in its boundary. This proves the asserted nonempty boundary and Theorem 1.

## 6. Bounded r gives many full size-d leave cliques with repeated holes

Now suppose r is bounded by a fixed constant R0. The number of retained cores is Omega(d), and their total boundary size is O_{R0}(d). Choose a constant integer T0, depending only on R0 and these uniform bounds, large enough that Omega(d) cores have |B_C|<=T0. Restrict to them.

On these cores consider the matrix

    M_CD=1_{S_C}^T K e_{v_D}
        =1_{S_C}^T Q 1_{S_D}-d|S_C intersect S_D|,

where v_D is a representative of D. Its rank is <=r+3. Its diagonal is minus the number of missing ordered closed-leave pairs in S_C (nonpositive); off-diagonals count cross leave edges (nonnegative). All possible missing or cross pairs occur only in the boundaries, so all entries belong to [-T0^2,T0^2]. Among rows with negative diagonal every row is distinct, since each is negative at its own coordinate but any different row is nonnegative there. A matrix of rank k with entries in an alphabet of length a has at most a^k distinct rows: choose k independent columns, whose coordinates determine every row. Thus at most (2T0^2+1)^(R0+3) of these supports fail to be full leave cliques. We obtain Omega(d) full disjoint leave cliques of size d, each with boundary <=T0.

For such S_C the original neighborhoods of all its members are pairwise disjoint and have size d. Its hole set H_C=V minus N_G(S_C) therefore has size s=N-d^2, and (7) gives

    R e_v=1_{H_C} for v in C.                              (8)

Rank R<=R0+3 and binary columns imply at most 2^(R0+3) distinct such holes (select independent rows). Hence for all sufficiently large d there are two disjoint full size-d leave cliques S_C,S_D, each with bounded boundary, having the exact same H.

All of H is low: any high column of R is -AQ e_w and so is nonpositive, while (8) and symmetry make R_{wv}=1 if w is in H. Also H cannot meet either core, since an odd-degree core vertex has an unmatched original neighbor in its own support.

For x in H (low), (8) and symmetry give R_{vx}=1 for every core vertex in C or D. By (7), Q_x has no original edge to either core. A point y in Q_x minus H has exactly one original neighbor in each S_C,S_D because both full cliques have hole H; those neighbors lie in B_C,B_D. Unique codegrees inject y into this ordered boundary pair, giving

    |Q_x minus H|<=|B_C||B_D|<=T0^2.                       (9)

Since q_x=s+#low original neighbors of x, (9) implies uniformly on H

    0<=l_x:=|N_G(x) intersect T|<=T0^2,
    0<=s-(Q1_H)_x<=T0^2.                                 (10)

This is actual repeated-hole geometry, not a prescribed matrix template.

## 7. Application: exclude the odd-square principal cubic branch

Assume an unbounded sequence of irregular witnesses with at most six distinct adjacency eigenvalues and principal irreducible degree p>=3. Irregularity gives d<lambda<d+1, hence irrational principal. The principal irreducible factor occurs with multiplicity one (connectedness and the simple Perron root follow from the preceding nearest-band results). The product of the remaining distinct irreducible factors, padded by X to degree three, is monic integral with roots bounded by B_*. Its missed nonprincipal multiplicity is p-1<=5. G26 already excludes even and nonsquare d. Theorem 1 now gives f=X(X^2-d) on the odd-square sequence d=m^2.

In fact all three roots 0,+m,-m occur. The second moment gives total +/-m multiplicity N-O(d), and zero adjacency trace forces both signs, since the bounded principal sector contributes O(d). If zero did not occur, rank(dI-A^2)<=p and rank Q<=p+1, contradicting tr Q=|T|~N/2 and ||Q||=O(d). Therefore p=3 exactly (at most six distinct eigenvalues). The symmetric matrix F=A^3-dA has image W_F of dimension three, namely the rational principal conjugate sector. This sector is A-invariant, with integral trace, and trace(A|W_F) is a multiple of m because all other eigenvalues are 0,+m,-m with integral multiplicities and tr A=0.

Take the repeated-hole full cliques of section 6 (bounded r=2), with a core vertex v in C, and the exact common hole H. Set

    g=A1=d1+u, e=1-1_H, h=A1_H.

For any z in Z, F e_z=g. For v in C, F e_v=g-e by (7),(8). Thus g,e are in W_F, and so is h=g-Ae. Every vector in W_F is constant on Z, since F is symmetric and its Z columns all equal g. In particular h_z is a constant integer. This integer tends to one: the H->T incidence is O(d) by (10), and the H->(high minus Z) incidence is o(N), by Cauchy and the exact codegree bound sum_v h_v^2<=d s+s(s-1)=O(N). Since all H vertices have degree d, ds~N/2, and |Z|~N/2, the remaining incidence divided by |Z| tends to one. Thus h_z=1 exactly eventually.

The vectors g,e,h form a basis of W_F. Indeed on v in C they have coordinates (d,1,0), on z in Z they have (d+1,1,1), and on x in H they have (d,0,h_x), with h_x<=l_x<=T0^2. The first two vectors are independent; if h were a combination of them the v,z coordinates would force h_x=d, contradicting the bounded value on H.

Use coefficients

    Ag=a1*g+b1*e+c1*h,
    Ae=g-h,
    Ah=a2*g+b2*e+c2*h.

Write b=|H intersect S_C|<=|B_C|<=T0 (H is disjoint from C). This bounded overlap is essential; do not assume H and S_C are disjoint before the trace step.

At v in C, q_v=d so (Au)_v=s, (Ag)_v=d^2+s, and (Ah)_v=s-b by A^2=J+dI-Q. At z in Z, (Au)_z=s, (Ag)_z=d(d+1)+s, and (Ah)_z=s. Comparing coordinates gives

    a1+c1=d, b1=s+d*c1,
    a2+c2=b, b2=s-b-d*a2.                                (11)

At any x in H, let l=l_x, h0=h_x and E=s-(Q1_H)_x; all are bounded by T0^2, with 0<=h0<=l. The same identities and basis coordinates give

    -c1*(d-h0)=d-l,
     a2*(d-h0)+b*h0=d+E.

Consequently c1=-1+O_T0(1/d) and a2=1+O_T0(1/d). The trace of the three-dimensional matrix is

    tr(A|W_F)=a1+c2=d+b-c1-a2.

It is an integer, and d+b is an integer. For sufficiently large d this forces c1+a2=0 exactly. Moreover that trace is a multiple of m, and d=m^2, 0<=b<=T0<m; hence b=0 exactly.

Equation (11) now gives a1-a2=d, b1=b2, c1=c2. Therefore Ag-Ah=d g and A^2 e=d g. Evaluate on x in H, where e_x=0 and sum e=N-s=d^2. Since g_x=d,

    (A^2 e)_x=d^2-(Qe)_x=d^2.

Thus Q_x is contained in H. But q_x=s+l_x and |H|=s imply l_x=0. The odd original degree d forces an unmatched original edge at x; its other endpoint must lie in Q_x subset H subset T, contradicting l_x=0.

This eliminates the odd-square principal cubic branch. Together with the earlier G26 even/nonsquare result it proves Theorem 2 for both nearest bands. The unrestricted root remains open.

## Verification and provenance

The graph extraction above is a mathematical proof using the preceding G26 and G25 estimates, not a complete Lean proof. The new finite graph-level statements include the balanced marked-support injection, true zero-codegree clique extraction, cross completeness, repeated-hole boundary-pair injection and final row contradiction; the scalar statements check energy, root elimination, quotient rounding and divisibility. The strict checker receipts are stored separately. Computational controls include genuine small C4-free graphs and synthetic coefficient ledgers, not large near-band realizations. The existing W103 and G16 contributions are not claimed as new results. Comprehensive external novelty is not established.
