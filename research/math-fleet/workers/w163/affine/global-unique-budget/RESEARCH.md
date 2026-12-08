# A global unique-direction budget: improve the universal defect coefficient from 1/8 to 11/120

Continuation of 2035850307f3d8e7bbde6911c8e549e796d7fdff and 4ff6fbf7acd86c7d3aef98919a32d014abadce1b. All spaces are over F_2. Internal research, no external novelty or root proof claim.

For any nonempty n-point binary affine restriction X, write u_X for the number of nonzero directions represented by exactly one unordered pair in X. With the existing definition delta_X=dim ker D_X-dim W_X, we prove
    60 delta_X + 11 u_X <= 11 binom(n,2).                 (T)
In particular delta_X <= (11/120)n(n-1), strictly improving the previous n(n-1)/8 bound. This is a global multi-level improvement, not an improvement to the asymptotically sharp 1/4 single-split coefficient. The constant is not claimed optimal.

## 1. Direction labels, pivots, and conservation

In a binary hyperplane split X=B union (t+C), use the earlier notation X_s=B intersect (C+s), m_s=|X_s|, J for shared nonzero directions, I for shared planes. Define d=dim ker D_I^T=|J|-rank D_I=S-rank R_*. The exact split formula is
    delta_X-delta_B-delta_C=d-loss,
    loss=(|J|-d_inter)+kappa >=0.
Every label g in ker D_I^T induces a cut on the clique X_s: its edge {x,y} has label g(x+y). The potential is unique modulo constants.

Call a shared direction light when p_a=q_a=1 and heavy otherwise. Its distinct occurrence block set T_a has cardinality 2 when light and at least 4 when heavy. In each block let ell_s count light edges. Let j1 count light shared directions and jmix count shared directions with exactly one of p_a,q_a equal to 1. Then
    sum_s ell_s=2 j1,
    u_X=u_B+u_C+n1-2j1-jmix,                            (1)
where n1 counts singleton sum blocks. Indeed the internal multiplicity is p_a+q_a, losing a unique child pair precisely when it has a shared direction; the cross multiplicities are exactly m_s, contributing a unique direction only at singleton blocks.

Choose a set F of d free coordinate positions for the space ker D_I^T, so projection onto F is an isomorphism. Such F exists by row reduction. For any block s, let J_s be its represented directions, and write
    P_s^actual=sum_{a in F intersect J_s} 1/|T_a|.
Each coordinate is counted once in total: sum_s P_s^actual=d. Since the projection onto every subset of F is surjective, |F intersect J_s| is at most the dimension of compatible direction labels in X_s, which is <=m_s-1 by cut potentials. If X_s contains four distinct points of zero sum, put f_s=1; otherwise put f_s=0. Such a four-point flat has two equal-direction opposite pairs, forcing even potential sum on its four points. This is one nonzero independent equation on potentials modulo constants, so the local dimension is <=m_s-1-f_s. Since a light direction occurs at most once as an edge of X_s,
    P_s^actual <= P_s=(m_s-1-f_s+ell_s)/4,               (2)
and hence d<=sum_s P_s. For singleton blocks set P_s=0.

## 2. Better random-order costs

Order the sum blocks uniformly at random. In X_s an edge of direction a is active if some block in T_a is later than s. As proved in 4ff6fbf7, rank R_* is at least the sum of the local active incidence ranks for every order. Consequently d is at most the sum of the expected local rank deficits m_s-1-r_s. For m_s=2 this cost is at most (1+ell_s)/4, since inactivity probability is exactly 1/|T_a|. For a singleton it is zero.

For m=m_s>=3, also choose a uniformly random order of the vertices inside X_s. Consider the first three vertices and their three distinct edge directions a,b,c. Let E_a denote inactivity (s latest in T_a), similarly E_b,E_c. If I0 of the three edges are inactive, the triangle deficit is max(0,I0-1). This is <=2 I0/3. A triangle with ell light edges has expected deficit <=(3+ell)/6. Averaging over triangles, expected ell is 6 ell_s/[m(m-1)], giving expected first-three deficit <=1/2+ell_s/[m(m-1)]. At each subsequent vertex i>=4 the i-1 rectangle counterpart blocks s+x_i+x_j are distinct, so the probability there is no active edge to an earlier vertex is <=1/i. If one exists the incidence rank grows by one. Thus a bound for the local expected deficit is
    A_s=L(m)-1/4+ell_s/[m(m-1)],                        (3)
where L(m)=3/4+sum_{i=4}^m 1/i.

When ell_s=0 the triangle bound has a geometric improvement. Call a triangle exceptional if all three occurrence block sets T_a,T_b,T_c coincide and have size 4. Otherwise, because each has size >=4, some pair of sets has union size >=5. Relabel that pair a,b. The triangle deficit is exactly
    1_{E_a and E_b} + 1_{E_c and (E_a or E_b)}.
The expected first term is 1/|T_a union T_b|<=1/5, and the second is <=Pr(E_c)<=1/4. Hence a nonexceptional heavy triangle has expected deficit <=9/20 instead of 1/2.

If z_s is the fraction of exceptional triangles, replace (3) for ell_s=0 by
    A_s=L(m)-1/4-(1-z_s)/20.                            (4)

## 3. Bound the exceptional triangles

Each T_a is invariant under translation by a (swap the alignment of any occurrence). For an exceptional triangle with directions a,b,c=a+b in X_s, its common four-element set is therefore exactly s+span(a,b). For a fixed edge {x,y} of direction a, T_a determines this plane uniquely; the third vertex must lie in the four-point plane x+span(a,b), outside {x,y}. Thus every edge is contained in at most two exceptional triangles, yielding z_s<=2/(m-2).

If X_s has no four-point flat then every edge is in at most one exceptional triangle. In particular for m=4 at most one exceptional triangle occurs, because every pair of triangles shares an edge. For m=5 with no flat, at most two edge-disjoint triangles occur: three would cover nine of the ten edges of K5, and their union has even degree at every vertex, while deleting just one edge from K5 has odd degrees at its endpoints.

For m=5 with a flat, at most four exceptional triangles occur. If any two share an edge, their four vertices form the exceptional affine plane and all four triples on it are exceptional. The three internal directions have occurrence block sets equal to the translate of this plane. No triangle containing the fifth vertex can then be exceptional, as it contains an edge inside the four-point plane but spans a different plane. If no two share an edge, the preceding edge-disjoint argument gives at most two. For m=6 without a flat, the edge-disjoint bound gives z_s<=5/20=1/4. With a flat the general bound gives z_s<=1/2.

## 4. Uniform local weighted inequality

From the two independent bounds on d, we may take the convex combination
    d <= sum_s (14 A_s+P_s)/15.
We now show for every nonsingleton block
    (14 A_s+P_s)/15 <= (11/60)(m_s+ell_s).               (5)

For m=2, both costs are <=(1+ell_s)/4; ell_s is 0 or 1, and the inequality follows in both cases. For m>=3, using (3) even when (4) is sharper, the upper bound has the form
    F0(m)+beta(m) ell_s,
    F0=(14/15)(L(m)-1/4)+(m-1)/60,
    beta=14/[15m(m-1)]+1/60.
Here beta<=31/180<11/60 for m>=3. At m=3 F0=1/2<=33/60. At m=7 F0=287/225<=77/60; each subsequent increment is 14/[15(m+1)]+1/60<=2/15<11/60, so all m>=7 are covered. For m=4,5,6, if ell_s>=1 then beta<=17/180, and each of F0(m)-(11/60)m is at most 11/300<4/45=(11/60)-(17/180). Thus the light contribution covers the excess.

The remaining six all-heavy cases use (4) and (2). Here are upper bounds for A_s,P_s:
    m=4, flat:       3/4,    1/2
    m=4, no flat:    57/80,  3/4
    m=5, flat:       23/25,  3/4
    m=5, no flat:    91/100, 1
    m=6, flat:       131/120,1
    m=6, no flat:    259/240,5/4
In each row (14 A_s+P_s)/15 <=11m/60 by rational arithmetic. Equality in the first row shows why the simple numerical argument reaches 11/60. This does not show the global bound is sharp.

A simpler preceding consequence, without the pivot combination or exceptional classification, is d<= (19/100) sum_{m_s>=2}(m_s+ell_s): use (3), L(5)-1/4=19/20, and decreasing harmonic increments. It already improves the former global coefficient to 19/200.

## 5. Telescope over all levels

Split recursively by binary affine hyperplanes until all leaves are singletons; this is always possible since two distinct points can be distinguished by a linear functional. Let all sums in this paragraph range over internal nodes. Write Q=binom(n,2), N1=sum n1, E_light=sum ell_s over all their blocks, and Loss=sum loss. Every unordered pair separates at exactly one node, hence sum bc=Q. By (1) and zero unique-direction count at leaves,
    E_light=sum 2j1=N1-u_X-sum jmix <=N1-u_X.
By (5) and zero singleton cost,
    delta_X+Loss=sum d <=(11/60)(Q-N1+E_light)
                         <=(11/60)(Q-u_X).
This proves (T), in fact the stronger bound with 60 Loss added to the left-hand side for any chosen split tree. QED.

The key difference from earlier induction is conservation of unique directions: each light shared direction uses two unique child pairs, while only singleton cross-sum blocks replenish them. This precludes simultaneous local 1/4 saturation across an entire split tree. The theorem controls the noncoboundary component, not the full Ramsey number. It does not prove the mixed triple endpoint.

## Verification

The exact deterministic audit independently constructs direction-plane incidence and anchored tetrahedron matrices for every node, computes free coordinates for the shared plane constraint system, checks exact triangle expectation formulas, exceptional counts, local weighted costs, direction conservation and the global inequality. Two V8 executions agree; exact source and receipt are included. The accompanying Lean file is a set of candidate local Boolean and rational arithmetic helpers, not a full formalization. Hosted pinned verification is requested, no stock root checker was run. Next investigate whether the four-point-flat block component responsible for the maximum in (5) is globally inefficient by further joint constraints, and whether the stronger global defect bound can improve any random-template suppression threshold. External priority remains unconfirmed.
