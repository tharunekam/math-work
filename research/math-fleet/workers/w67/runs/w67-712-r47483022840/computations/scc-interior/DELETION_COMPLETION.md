# Inactive deletions force a large face-completion mass

The zero-marginal case of the deletion at arbitrary positive vertex weight appears in SECOND_ORDER.md (d175b72458e8c03520419d8649e95470770b79a4). The following statements retain a positive missing marginal and quantify exactly how weighted completion and face losses alter the reduction.

Let S=3∑p_v r_v²+8M=2Z<1 at a positive, support-minimal stationary violating representative, and δ=1−S. In the argument only the expression S=2Z requires stationarity. A face f can be completed by a set of fourth vertices into alternating directed squares. Write C_f for their total mass. Each selected face is a three-vertex directed path if the cover has been chosen inclusion-minimal, since any other triple covers no square. The local inequalities below even allow extraneous selected faces, with C_f=0 when appropriate.

For a vertex v in A, let O=N⁺(v), I=N⁻(v), and remove v together with I, retaining all other A vertices and the B vertices in O. The induced cover still hits all its squares. Its retained mass is L'_v=A−p_v+U_v, where A is the mass of v's part. If U_v≥1 then L'_v≥1, and its score S'_v is at least one by minimal support. For any other v it satisfies S'_v≥1−(1−L'_v)_+³ by the same minimal support (and the small-mass inequality).

For each w≠v in the same part put A_w=mass(u∈O:u→w), D_w=mass(z∈I:w→z), and Q_v=∑_w p_w A_w D_w. This is the total product, without p_v, over directed squares that contain v. On removing I, w's squared deficit rises by at most 2(A_w+r_v)D_w: its retained outgoing mass is U_v−A_w, so its retained deficit is at most A_w+r_v. The corresponding decrease of the positive part is at most D_w. The retained O rows keep their outgoing masses. Thus

    S'_v−S ≤ 6Q_v + 6r_v B_v − 3p_v r_v² − 3J_v − 8M_lost(v),

where J_v=∑_{z→v}p_z r_z² and B_v=∑_w p_w D_w=∑_{z→v}p_z(A−U_z); here for z in the opposite side A−U_z is the mass of all A vertices sending to z. This pointwise inequality needs no stationarity or minimization.

Let M_opp(v) count selected face products across the triples of vertices opposite v on its squares. Each such face occurs once, because its fourth vertex is fixed. Every one is lost in the deletion, as it contains some z∈I. The other way to hit such a square is by an incident selected face f. It covers products at most C_f·prod_{u∈f minus v}p_u. Therefore

    Q_v ≤ M_opp(v) + ∑_{f∋v} C_f prod_{u∈f minus v}p_u.
    M_lost(v)=p_v g_v+M_opp(v)+M_extra(v),   M_extra(v)≥0.

For a vertex with r_v=0 this yields

    δ+3J_v+2M_opp(v)+8M_extra(v)
      ≤ ∑_{f∋v} (6C_f−8p_v) prod_{u∈f minus v}p_u.

Some incident selected face consequently has C_f>4p_v/3. Every C_f in this sum is at most R_v=max(A−p_v,U_v,B−U_v), with B the opposite part mass: when v is the middle of its path, the completion is in v's own part; when v is one of the two endpoints, completions come from O or I. In particular (6R_v−8p_v)g_v≥δ+3J_v, so g_v>0 and R_v>4p_v/3. This quantitative condition uses the objective gap and applies to wall vertices as well as strictly inactive ones. For an arbitrary v, replace the left by δ−(1−L'_v)_+³+3p_vr_v²+3J_v+2M_opp(v)+8M_extra(v), and add 6r_vB_v on the right.

## Weighted average of all deletions

Write a selected path as a→i→b, with a,b in the same part. A deletion in that part loses this face if the deleted vertex is a or b, or if i sends to it. Its total weight is U_i+p_a, since i sends to b and receives from a. A deletion in i's part loses the face if it selects i or if it receives from a or b. This union has mass U_a+C_f, since i receives from a, and an outgoing neighbour of b outside N⁺(a) is precisely a possible fourth vertex completing the path. Therefore

    ∑_v p_v M_lost(v) = ∑_{f=(a→i→b)} p_ap_ip_b (U_i+p_a+U_a+C_f).

Write Q for total square product mass. Then ∑p_v Q_v=4Q. The sum of deleted variances becomes 3∑_z p_z r_z²(p_z+U_z). Define oppMass(z) and Z_opp(z) to be the total mass and first residual moment in the side opposite z. Summing the first pointwise inequality gives the support-minimal scalar condition

    δL − ∑_v p_v(1−L'_v)_+³
      ≤ 24Q + 6∑_z p_z(oppMass(z)−U_z)(Z_opp(z)−I_z)
        − 3∑_z p_z r_z²(p_z+U_z)
        − 8∑_{f=(a→i→b)} p_ap_ip_b (U_i+p_a+U_a+C_f).

Here Z_opp(z)−I_z=∑_{z→v}p_v r_v. The finite cover may be chosen minimal before minimizing weights; positivity makes removing an unused face strictly decrease the score.

## Verification

Run `node verify_deletion_completion.mjs` and compare with `deletion_completion_receipt.json`. Across 25180 weighted minimal-cover examples, all 149320 direct vertex deletions obey their pointwise score and square-charge inequalities, including 84712 inactive deletions. Every one of 59260 selected-face weighted loss identities and all 25180 global averages matched. Actual scores of these examples need not be minima; the diagnostic checks score differences directly and does not assume δ>0 there. DeletionCompletion.lean records the local scalar budget, its marginal consequence and the existence of a face whose completion weight exceeds 4p_v/3. Pinned Lean checks are pending. The source argument extends the coefficient-six unit-coordinate deletion of REDUCTION.md (10b4b8a7dc3bd5fea9b48c948c1a0a50fca5f4c9).
