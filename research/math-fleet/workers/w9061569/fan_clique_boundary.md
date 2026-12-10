# Fan-wedge charging, exact unit-clique incidence, and the last optimized equality exclusion

Continuation of fan_block_boundary.md, double_optimizer_boundary.md, and equitable_refinement_boundary.md. This proves the last t=28,s=697 histogram impossible for all sufficiently large even q. Together with the previous double-optimizer classification it closes every optimized scalar equality histogram that passes the earlier scalar tests. It does not settle positive optimized slack or the H2 Ramsey root. W103 attribution unchanged.

## Finite fan-wedge charge

Let G be simple C4-free, L its zero-codegree leave on distinct vertices, q even, U a set of degree-q vertices, and H disjoint from U. Let J_h consist of degree-(q+1) vertices with unique leave neighbor h, J the disjoint union of these sets, and B_w=N_G(w) minus {h} for w in J_h. Such w is adjacent h by the odd-neighborhood argument. For each h the B_w are disjoint. Put M_h=U minus their union. By the established fan-block lemma every degree-q vertex in a block has one leave neighbor in each other block and none in its own. Consequently if distinct x,z are in B_w and a center y in U has both x,z as leave neighbors, then y lies in M_h.

Write F=L[U], W_y(F) for the number of unordered nonadjacent pairs in N_F(y), and W(F)=sum_y W_y(F). Each such nonadjacent pair has a unique common original neighbor w. Charge the wedge to (w,{x,z},y). If w in J_h then y in M_h; if w outside J the center can be anywhere in U. Thus

    W(F) <= |U| sum_{w outside J} binom(d_U(w),2)
          + sum_h |M_h| sum_{w in J_h} binom(d_U(w),2).
    W_y(F) <= sum_{w outside J} binom(d_U(w),2)
          + sum_{h:y in M_h} sum_{w in J_h} binom(d_U(w),2).

With D=max_w d_U(w), the global bound is at most binom(D,2)(|U||V minus J|+sum_h |M_h||J_h|). Since each y in U has at most one neighbor in each J_h (two fan vertices already share h), exact missing incidence gives

    sum_h |M_h|=(|H|-q)|U|+sum_{w outside J} d_U(w).

## Unit-clique extraction and uniqueness

A finite simple graph F_q on tq+O(1) vertices for fixed t, maximum degree q+O(1), sum_y |d_F(y)-q|=O(q), and W(F)=O(q^2), can be edited into a disjoint union of t cliques of size q+O(1) with O(q) edge changes. Proof: after r<t clusters with O(q) boundary edges have been removed, the remainder has (t-r)q+O(1) vertices and retains the degree-defect and wedge budgets. Choose a vertex y with q|d(y)-q|+W_y=O(q) by averaging. Its closed neighborhood S has n=q+O(1) vertices and m=W_y=O(q) missing internal edges. Its boundary equals sum_{x in S}d(x)-n(n-1)+2m <= n(q+C-n+1)+2m=O(q), where max degree <=q+C. Remove S, repeat exactly t times, and absorb the O(1) remainder at O(q) cost. All constants depend only on fixed parameters.

This partition is unique up to relabeling and O(1) moved vertices: for any two such partitions, a class S meets some class T of the second in Omega(q) vertices; the product |S intersect T| |S minus T| is at most the O(q) missing internal edges of S plus O(q) crossing edges of the second partition. Hence |S minus T|=O(1). The matches are bijective by the class sizes. The same argument shows any bounded-class partition with O(q) crossing leave edges is a coarsening up to O(1) vertices.

## Application to t=28,s=697

Assume an unbounded sequence of even q witnesses. Use the established G22 double-optimizer boundary estimates: v heavy low, H=N(v) of size q, U=C minus (H union {v}) of size 28q-116, O high of size q^2-28q+88, R,ell,m-a=O(1), L_UO=O(1), e_O=O(1) (defect_recycling.md), all light C-neighbor counts uniformly bounded, and |J_h|=q+O(1) uniformly. The clean types T,V0,V1 have populations 2q+O(1),10q+O(1),16q+O(1), respective surplus z=14,24,25 and H-adjacency eta=0,1,1. Their cross-type leave edges total O(q), as proved in equitable_refinement_boundary.md. The clean T rows have U-neighbor profile (4,2,8), the clean V0 rows with a T neighbor have (1,8,14), and almost every V1 row has (1,5,18). All but O(1) U rows satisfy the appropriate profile. (The latter follows from T's 8 V1 neighbors and V1 having at most one T neighbor, by reciprocity.) No root proof or external novelty assumed.

The degree and fan estimates give D=O(1), |V minus J|=O(q), sum_h |M_h|=O(q), max degree of F=q+O(1), total degree defect O(q) (external leave to H is at most the total missing incidence, U-O bounded, v one possible endpoint). Thus W(F)=O(q^2) and the extraction lemma gives 28 classes of size q+O(1). By the cross-type leave bound they are pure except O(1) vertices: 2 T classes, 10 V0 classes, 16 V1 classes.

## Uniform exact fan occupancy, not just approximate occupancy

Put E=O minus J. Positive-surplus O vertices number O(1) because R=O(1). Every zero-surplus O vertex has a unique leave neighbor; if it is in H the vertex is in J, otherwise its edge goes to U,O,{v}. These possibilities contribute at most L_UO+2e_O+ell=O(1) vertices. Hence |E|=O(1) and |J|=q^2-28q+O(1).

Every w in J has exactly 29 low neighbors, one in H (its unique leave neighbor), none v, hence exactly 28 in U. Because the B_w of each fan are disjoint, |M_h|=|U|-28|J_h|=O(1) uniformly. Each y in U has d_C(y)=z_y=O(1) and no v neighbor, hence q-O(1) neighbors in J, in distinct fans. So y misses only O(1) fans uniformly. Any leave neighbor of y in H must be a missing fan, because a J_h neighbor witnesses codegree with h. Its external leave degree is therefore uniformly O(1), and d_F(y)=q+O(1) uniformly. The center-specific wedge bound gives W_y=O(q) uniformly, since outside-J witnesses number O(q), and y misses only O(1) fans of size O(q), with at most binom(D,2) pairs per witness.

For the extracted classes S_i and any y, writing n_i=|N_F(y) intersect S_i|, for i!=j one has n_i n_j <= W_y+e_F(S_i,S_j)=O(q), by partitioning the cross pairs into nonedges and crossing edges. At least one n_i is Omega(q), so all others are O(1), and the dominant one is q+O(1). Assign every vertex to its dominant class; only O(1) vertices move, since each departing vertex was missing q-O(1) internal leave neighbors and total missing edges O(q). Absorb the bounded remainder in the same manner. All classes retain sizes q+O(1) and type purity up to O(1). Now every vertex has q-O(1) leave neighbors in its own class.

If two vertices x,z of the same class shared an original fan vertex w in J_h, their q-O(1) common leave neighbors in that class would all lie in M_h by the wedge charge. This contradicts the uniform |M_h|=O(1) for large q. Thus **every** fan vertex has at most one neighbor in each class; since it has 28 U neighbors it has exactly one in each of the 28 classes. This conclusion includes the previously exceptional W rows.

## Exact sizes and second-order contradiction

Let S_i be a unit class of type surplus z_i (14,24,25). Since all but O(1) of its vertices have that surplus, and E has only O(1) total U-degree (each exceptional O vertex has bounded U-degree), exact occupancy gives

    |J|=sum_{y in S_i} d_J(y)
       =q |S_i| - sum_{y in S_i} z_y - sum_{y in S_i} d_E(y)
       =(q-z_i)|S_i|+O(1).

Write |S_i|=q+c_i, c_i bounded integral. Comparing with |J|=q^2-28q+O(1) yields (c_i-z_i+28)q=O(1), hence exact |S_i|=q+z_i-28 for large q. There are two classes of size q-14, ten of size q-4, sixteen of size q-3.

Let S be the union of the sixteen V1 classes. Then |S|=16q-48 and S differs from the clean V1 type in only O(1) vertices. Choose a clean T vertex y outside S, with no E neighbor, all U-neighbor rows clean and unaffected by S's bounded symmetric difference from V1. This is possible: remove radius-two original U-neighborhoods of the O(1) exceptional U vertices and symmetric difference, and U-neighbors of E; U's original degree and E's total U-degree are bounded. T has 2q+O(1) vertices.

The chosen y has no H or v neighbor, exactly 14 U-neighbors and q-14 J-neighbors. Its four T-neighbors have 8 neighbors each in S, two V0-neighbors (each has a T neighbor, hence the B profile) have 14 each, and eight V1-neighbors have 18 each. Every J-neighbor has 16 in S by exact occupancy. Thus

    sum_{x in N_G(y)} |N_G(x) intersect S|
        =16(q-14)+4*8+2*14+8*18
        =16q-20.

Since y outside S, C4-freeness forces this sum <=|S|=16q-48. Contradiction by 28. The exact second-order step is formalized in regular/FanCliqueBoundary.lean (fan_clique_t28_contradiction, finite incidence sums and counts), not the complete graph-level asymptotic proof.

Consequently the t=28,s=697 histogram is impossible for all sufficiently large even q. Combined with double_optimizer_boundary.md, every optimized scalar equality histogram passing all earlier tests is excluded (fixed even t, odd s in range, equality at integer 2<=u<=t/2). This does not exclude all histograms, arbitrary regular graphs, or universal H2 orders.

## Verification

Local exact integer audit passed 281 genuine C4-free graphs (266 irregular), 171 finite charge bounds, 3797 witness-specific and 397 center-specific charges, 11 balanced missing identities, 25425 cluster cut ledgers (16734 positive), 15 perturbed clique controls and 175 clusters, 2380519 product checks and exact recovery, 62617 original codegree ledgers (8958 tight nonempty), 4986 boundary arithmetic replays, and a 28-unit abstract quotient satisfying earlier first-order equations but failing both T second-order rows. Ten positive fan wedge charges and eleven outside charges. An initial stopping heuristic failed on accumulated bounded remainders; fixed exactly t extraction steps, as in the proof. Repeat byte-identical. Audit source SHA256 b7965f5000f4b0c100780d420c55a3fd06867d37d8090611dde29334e1e925dd; JSON SHA256 4adc3a09a045c577d6ac5ca35befe007270277a43e51e19ceeec49a16b4c6d81. Full local research note SHA256 ece69caf02ef47720a231099e3fc62b2775d8ac0d653b7014d6ebef7dd9ead41.

Actual strict checker run 48540161369 job 149129881627 passed seven declarations, source blob bf8e4e66aa6ef5d4664ebf59d018d2d56a7f9290 SHA256 d7b8a760e519a90daa848b4d975352c4cfdd6cb5cd039f45c194340cd697e4ef, immutable and current bytes matched. The receipt and all original ten revalidated declarations are archived in verification/g22/fan-clique-and-original-compiler-receipts.json. Formal graph-level gap and root remain open.
