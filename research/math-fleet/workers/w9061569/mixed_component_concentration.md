# Mixed regular-component transport and quadratic minority rigidity

G23 continuation of clean_component_transport.md, not a root solution. W103's rounded-cut attribution is unchanged. The full-leave result does not assume a clique packing. The clean cross-cell result covers general h, including h>=3. No external novelty claim.

## 1. Exact full-leave mixed-component ledger (no packing assumption)

Let G be a finite simple C4-free graph on N vertices, with minimum degree d>=2 and maximum degree D. Its leave L joins distinct vertices with no common G neighbor. Let S be the union of any selected nonempty family of whole connected L-components, each regular in L, and suppose that every vertex of S has the same original degree k (not necessarily d). Group these components by their L-degree r, writing S_r for each union. Let M=|S|, E=V\S, e=|E|, m=max_r |S_r| and b=M-m. Choose a largest group S_0.

The exact matrix identity is A^2=D_G-I+J-L, with D_G the original degree diagonal. Its commutator gives AL-LA=(g_i-g_j)(1-A_ij) entrywise. Thus AL=LA on S x S. Because the selected components are whole L-components, the A block A_{K,J} for two selected components obeys A_{K,J} L_J=L_K A_{K,J}. Sum entries using the column/row regular degrees r,s: (r-s) sum A_{K,J}=0. Hence no original edges join distinct degree groups. This does not require G regular on E.

For r != s, every pair x in S_r,y in S_s lies in different L-components, and therefore has exactly one common original neighbor. That neighbor cannot be in any S_t (one of its two incidences would be a forbidden different-type edge). Hence with a_r(w)=|N_G(w) intersect S_r|,

    |S_r| |S_s| = sum_{w in E} a_r(w) a_s(w).

Summing over unordered pairs of types, P=sum_{r<s}|S_r||S_s|, gives the exact ledger
    2P = sum_{w in E} [(sum_r a_r(w))^2 - sum_r a_r(w)^2].
Since sum_r |S_r|^2 <= m M and each outside vertex has at most D neighbors,
    M b <= 2P <= e D(D-1).                                  (1)

For any v in S\S_0, every one of the m vertices of S_0 has a unique common G neighbor with v, all in E. Each neighbor w in E can account for at most D-1 of them, so with a_v=|N_G(v) intersect E|,
    m <= (D-1) a_v.                                         (2)
The unordered pairs of E-neighbors for distinct minority vertices are disjoint by C4-freeness. Therefore
    sum_{v in S\S_0} a_v(a_v-1) <= e(e-1).                    (3)

These are graph-level identities and inequalities, not merely prescribed Gram conditions. In particular, a first-moment minority estimate of order e can be amplified to order (e/d)^2.

## 2. Uniform near-square quadratic minority theorem

Fix integers B>=0, C>=1. Suppose
    d^2-Bd <= N <= d^2+Bd,    e<=Cd,    d>=16(B+C+2).
Then the conclusions are
    D<=d+B+2,
    b<=2e,
    a_v>=d-2B-3C-1 for every minority v,
    b<=2C^2.                                                (4)

Proof: unique length-two incidences out of a maximum-degree vertex give D(d-1)<=N-1. Since d>=B+2 this implies D<=d+B+2 (indeed the strict inequality follows by direct multiplication). Thus D<=17d/16 and M>=15d^2/16. In particular D(D-1)<=2M, and (1) gives b<=2e. Then m=N-e-b>=d^2-(B+3C)d. From (2) and D-1<=d+B+1,
    (d+B+1)a_v >= d^2-(B+3C)d.
But (d+B+1)(d-2B-3C-1)=d^2-(B+3C)d-(B+1)(2B+3C+1), so a_v>=d-2B-3C-1 (in fact strict). The threshold implies a_v>=3d/4, a_v-1>=11d/16; hence 2a_v(a_v-1)>=d^2. Now (3) yields b d^2/2<=e(e-1)<=C^2 d^2. Divide by positive d^2.

Consequently, at most 2C^2 vertices belong to all nonmajority regular leave-degree groups together. Every selected component of a nonmajority type has order <=2C^2. This bound is uniform in the large degree d; it is not just an O(d) concentration estimate. It is conditional on the selected family covering N-O(d) vertices. It does not assert that arbitrary witnesses have such a family.

## 3. Exact fixed-offset Ramsey midband consequence

Put N=(d+j)^2+floor((d+j)/2)+eta with fixed integer j>=0, eta in {0,1}; these are the actual midband orders with d=m-j. Assume the selected components in section 1 all have original degree d. If
    d>=max(4(j+2)^2, 16(2j+1+C+2), 4C^2+2)
and e<=Cd, then ALL selected regular leave components have exactly the same leave degree.

Indeed B=2j+1 is valid in section 2. Set L0=N-1-d(d-1)=(2j+1)d+j^2+floor((d+j)/2)+eta-1. The first threshold gives L0<(2j+2)(d-1), so D-d<=2j+1 from D(d-1)<=N-1. For every original-degree-d vertex v,
    deg_L(v)=L0-sum_{w in N_G(v)}(deg_G(w)-d)
             >= L0-d(2j+1)
             >= floor(d/2)-1.
Any selected component thus has at least floor(d/2)>=2C^2+1 vertices. By (4) no minority component exists. This excludes mixed regular-degree component profiles in a genuine fixed-offset band; it neither excludes single-type leaves nor proves universal forbidden orders.

## 4. Clean regular cross-cell components with arbitrary hole count

Now take d disjoint nonempty leave cliques (cells) whose covered vertices C0 have original degree d. Let H be the holes, X the covered vertices adjacent in G to H, F the cross-cell leave graph, and call a component clean if it avoids X. Select any family of clean regular F-components, union S, group by F-degree r, E=C0\S, e=|E|, M=|S|, m=max |S_r|, b=M-m. The previous clean_component_transport.md establishes A F=F A on clean pairs (with the covered restriction), since all clean vertices meet every cell exactly once and have no original neighbors in H. The same block sum argument gives no original edges between distinct selected F-degree groups.

Here different-type pairs have exactly one common G neighbor except when in the same cell, in which case they have none. Let Z be the number of same-cell different-type pairs and let t be the maximum cell size. Every such pair uses a minority vertex, so Z<=(t-1)b. Their common neighbors are all in E: no original neighbor of a clean vertex is a hole, and any selected degree group cannot neighbor both types. Hence
    2(P-Z)<=e d(d-1),  M b<=2P,
    (M-2(t-1))b<=e d(d-1).                                 (5)
For every minority v, at most t-1 majority vertices share its cell:
    m-(t-1)<=(d-1)a_v,
    sum_minority a_v(a_v-1)<=e(e-1).                         (6)

For saturated size-d cells (so |C0|=d^2), e<=Cd and d>=16(C+1), (5) gives b<=2e because d^2<=2(M-2(d-1)). Then m>=d^2-3Cd. From (6), a_v>=d-4C (compare the product (d-1)(d-4C) with the lower bound m-(d-1)); consequently 2a_v(a_v-1)>=d^2 and b<=2C^2 as above. This applies to any h and any selected clean regular component degrees; it extends the two-hole pair-transport argument to a multi-type global budget.

If N=d^2+h, min degree d, h<d-1, covered-degree rigidity is supplied by the earlier near-clique theorem. For w in H set s_w=deg_G(w)-d>=0 and t_w=deg_{G[H]}(w); then s_w<=t_w because a hole has at most one neighbor in each of the d cells. The exact deficit identity is
    h-deg_F(v)=sum_{w in N_G(v) intersect H} s_w + deg_L(v,H)
for every covered v. Summing and using the leave-degree row formula at each hole gives
    sum_{v in C0}(h-deg_F(v))
      = h(d+h-1) + sum_{w in H} s_w(1+s_w-2t_w) - 2 e_L(H)
      <= h(d+h-1).
The last inequality uses integer s_w>=0, t_w>=s_w; if s_w>0 then 1+s_w-2t_w<=0. Thus F has maximum degree h, and if the dominant clean regular group has m>h(d+h-1) vertices, its degree must be h. In particular for fixed h,C, at all sufficiently large d, any such clean regular family covering d^2-O(d) vertices has h-regular dominant group and at most 2C^2 lower-degree selected vertices. Irregular hole degrees are allowed.

## 5. Clique-component subtype: partial-label intersections demand exterior capacity

For s>=2, select clean F-components which are cliques of size s. Let S be their union, E=C0\S. Each such K has s distinct cell labels, and its vertices are pairwise leave-adjacent, so every original neighborhood meets K at most once. The transport count function for K is harmonic on every selected component J of the same degree s-1, hence constant on J. Thus every selected component block, including the self-block, is a zero block or a permutation matching. Each vertex of K has the same exterior original degree a(K)=|N_G(v) intersect E|.

For distinct K,J let l=|labels(K) intersect labels(J)|, let q count selected components adjacent by a matching block to both, and let z count vertices of E adjacent to both K and J. Exact pair counting gives
    s q+z=s^2-l.
In particular 0<l<s forces z>=s-l (and z congruent -l mod s).

In saturated size-d cells at order d^2+h, two cells have at most h cross-leave edges: each cell's d^2 disjoint original-neighborhood incidences cover d^2 vertices, so the two reach sets intersect in at least d^2-h vertices; the common middle vertices inject into endpoint pairs. Thus at most h selected cliques contain any given two cell labels.

Let m_i count selected K containing label i. Fix v in K of label i. For each J containing some other label of K but not i, the shared label forces q<=s-1 in the exact count; v has s distinct common-neighbor incidences with J and at most q from selected components, so some exterior neighbor of v reaches J. A fixed exterior neighbor has at most d-1 remaining neighbors, hence reaches at most d-1 such J. By the first Bonferroni bound the number of J is at least sum_{j in labels(K)\{i}} m_j - binom(s,2)h, since each pair of labels occurs in at most h cliques. Consequently
    sum_{j in labels(K)\{i}} m_j <= (d-1)a(K)+binom(s,2)h.
Sum over all selected vertices. The left side equals (s-1)sum_i m_i^2. The sum of a(K) over vertices is the edge count between S and E and is at most d|E|. Hence
    (s-1) sum_i m_i^2 <= d(d-1)|E| + binom(s,2)h|S|.
By Cauchy,
    (s-1)|S|^2 <= d^2(d-1)|E| + d binom(s,2)h|S|.           (7)

If |E|<=Cd, divide by d^3 and use |S|=d^2-|E| to obtain
    |E| >= (s-1)d - 2(s-1)C - binom(s,2)h.
In particular h=3, s=4 requires |E|>=3d-O_C(1); clean cross-leave four-clique profiles with fewer than (3-epsilon)d exceptional covered vertices are impossible for sufficiently large d. This is independent of PSD and does not presume clique-component existence. No claim of a prescribed separator passing all earlier tests.

## 6. Exact tests and formal verification scope

Actual graph control without any packing: a graph formed by triangles {0,1,2}, {2,3,6}, {3,4,5} sharing only successive articulation vertices. It is C4-free, d=2,D=4. The original-degree-two selected leave components are K_{2,2} on {0,1,4,5}, leave degree 2, and singleton {6}, leave degree 0. E={2,3}; four cross-type pairs have exactly their respective common neighbor in E, and (2)-(3) are nonvacuous. This confirms that unlike-degree clean/regular transport does not by itself eliminate all mixed components.

Two exact Python audits were executed twice with byte-identical results. Packed/cross-cell audit: 24 actual graphs, 20250 markings, 518 family ledgers, 253 uniform clique exterior counts, six positive partial-label clique pair ledgers, 74 saturated deficit ledgers (two irregular-hole controls), 394530 scalar profiles, 394450 strict scalar improvements, 80 separating scalar profiles. No positive mixed-degree clean cross-cell family was found; that is a testing limitation. Unpartitioned-leave audit: 143 actual graphs, 1206 leave degree rows, 95 group ledgers, one genuine mixed-degree pair profile and minority row, 18480 near-square profiles, 15040 strict pair improvements, 16160 actual-band arithmetic checks. Scalar profiles are necessary numerical tests, not graph realizations.

Local source SHA256 values:
    erdos552_mixed_component_concentration_audit.py 86c94238051a842215c9fcfe867f884340526c0d6349083fe182434bc1de3757
    erdos552_mixed_component_concentration_audit.json b307da208a3e115beee1699de1f307888a392677c6430f89c893c010a8b9b2e7
    erdos552_mixed_leave_concentration_audit.py 22f12ad86057324375f83469e0082fd232c8a27211a9615473ff46de1ca2f248
    erdos552_mixed_leave_concentration_audit.json d4a39e0eb8003a42cd5427152bb0744131a0acac3eb61710ad6103a96c36a36e

MixedComponentConcentration.lean contains six scalar declarations. MixedLeaveConcentration.lean contains the finite rectangular block-zero transport theorem, group squares and five scalar threshold/budget lemmas. Record actual compiler receipt separately, not inferred from a queued run. The full graph extraction, fixed-offset corollary and clique label bound (7) remain mathematical proofs, not end-to-end Lean formalization.

The root is open. The remaining obstruction is to control witnesses with many irregular/mixed-original-degree leave components or no near-full clean regular component family. Unrestricted regular original graphs are not excluded by the new concentration theorem.
