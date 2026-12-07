# Adjacent spheres on the small upper tail of every even principal level

Use the original four marked steps on G = SL₂(ℤ/n), for even n, with signed sphere sizes g_j and signed diameter D. Let V_j be the population of the signed upper tail starting at j. Let Q be the projective quotient, h_j its sphere sizes and U_j its upper tail, written also for its population when used in a formula. The full registered unimodality assertion remains open.

For every sequence of even n tending to infinity and radii j with V_j=n^{o(1)} and g_j>0,

    limsup g_(j+1)/g_j ≤ 1.

This holds separately for **each adjacent pair** in that part of the original profile. At any genuine strict increase in this range, V_(j+3)/V_j tends to zero. If V_j stays bounded then there is eventually no increase. No spectral gap estimate is required. In particular the signed penultimate/antepenultimate ratio has limsup at most one whenever the signed terminal population is subpolynomial: at a penultimate rebound the two compared ranks are O(g_D), by the sector bound below. The final ratio has the stronger explicit right-neighbor estimate in contacts.md.

## A graph controlling the first homology of an arbitrary induced tail

Let σ be the shortest nontrivial integral projective principal relation at level n, counted in the three marked letters. It tends to infinity at least proportionally to log n. For instance the entries of a word of length k in S,T,T⁻¹ are bounded in magnitude by 2^k, so a matrix congruent to ±I with all entries of magnitude less than n−1 must equal ±I. The sharp arithmetic systole estimate may equally be used. The inequalities involving L below assume σ>12 and set L=floor((σ−1)/4).

The native hexagons are the translates of the two-sided rotation-translation face from (ST)³. Every T edge belongs to a unique native face. Every rotation edge belongs to two faces. Every projective vertex belongs to precisely the two faces on its rotation edge. The global dual graph (a node per face, an edge per shared rotation edge) is cubic. This is the quotient by the level subgroup of the trivalent tree of native integral faces. Equivalently, the universal complex is the tree of hexagons for C₂*C₃; the faces are disks with disjoint shared rotation sides. A simple m-cycle in the dual graph yields a noncontractible marked loop of length at most 2m. Use one translation edge between the entering and exiting rotation side at each face. Consecutive chosen translations meet on the same rotation side and are connected by at most one rotation. The resulting loop represents the dual cycle under the retraction onto the dual graph. In particular its girth is at least σ/2.

For each connected component C of the induced projective tail at j, fill its complete native faces and denote its first mod-two Betti number by τ. Enlarge it to the union of all native faces incident to a vertex of C. This union retracts, up to homotopy, onto the connected graph H induced by those faces in the dual graph. Indeed the disks meet along disjoint intervals without triple intersections. Equivalently collapse each selected rotation side to a point and collapse each face onto a star. Thus |H|≤2|C| and H has maximum degree three.

The map from the filled C into this union is injective on first homology. If an F₂ cycle of C bounds in the larger complex, each selected face of a bounding 2-chain exposes **all three** of its translation edges in that boundary, since no other face has these edges. Their endpoints exhaust the six face vertices. The component is induced, so all edges of this face were already present, and it was already filled. The original cycle therefore bounds in C. This proves τ≤β(H). Injectivity for generic subgroups of free groups is not needed.

## An elementary girth bound with the tree term removed

For a connected graph H with maximum degree three, at most v vertices, and girth greater than 2L, one has

    (β(H)−1)_+ ≤ v log₂(v)/(2L).

For a tree or a unicycle the left side vanishes. Otherwise prune its degree-one vertices; the remaining connected graph has minimum degree two, e edges, v'≤v vertices and b=2(e−v') vertices of degree three. Choose a uniform oriented edge and extend by L nonbacktracking transitions, choosing each allowed successor uniformly. The current edge is uniform at each step (its reversed predecessors have equal incoming probabilities summing to one). Conditional on the initial edge the expected path entropy, averaged over that initial edge, is L·3b/(2e) bits. Given the initial oriented edge, the terminal vertex distinguishes all length-L extensions: two paths give a cycle of length at most 2L. Their entropy is thus at most log₂ v. It follows that e−v'≤e log₂(v)/(3L)≤v log₂(v)/(2L), proving the claim. The choice of L above gives 2L<σ/2.

## Every even upper layer

The existing four-layer contraction at structure/terminal-four-layer-contraction.md gives, component by component,

    Δ_C = |C∩L_(j+1)|−|C∩L_j| ≤ 3(τ−1)_+ − |C∩U_(j+3)|/2.

To see the simplification in the presence of a face, its native face union has at least one component, with cycle rank at most τ and no isolated lowest-layer vertices. In the faceless nonsingleton case the coefficient is at most 2(τ−1); a singleton contributes −1. Apply the girth bound to H for each C and sum. Different components' dual neighborhoods may overlap; summing their individual upper bounds uses only Σ|C|=U_j. This proves the uniform, finite-level inequality

    h_(j+1)−h_j ≤ ε U_j − U_(j+3)/2,
    ε = 3 log₂(2U_j)/L.

It applies at every j≥1 on a nonempty tail, with no a priori size bound. It becomes informative when ε is small. Suppose U_j is subpolynomial, so ε=o(1). The signed upper population differs from twice the projective one by at most four: the only fibers straddling the boundary are at exponents ±(j−1) or ±(j−2) of the pure translation. Indeed the shorter sign has only pure translation words (flip one rotation in a mixed word to obtain the opposite sign), and the sign gap is at most two. Hence |g_j−2h_j|≤4. At any true signed increase Δ=h_(j+1)−h_j≥−4, and

    U_(j+3) ≤ 2εU_j+8.

If U_j stays bounded then every component has τ=0 for sufficiently large n: its incident dual graph has fewer vertices than the girth. The already proved original signed rank-one criterion at structure/terminal-signed-rank-one.md rules out any increase (j≥3 eventually on such a tail). Otherwise take a subsequence along which U_j tends to infinity. Cubicity and the existence of a predecessor give h_(j+1)≤2h_j for j≥1 and h_(j+2)≤4h_j. Thus (1−2ε)U_j−8≤7h_j. Combining with Δ≤εU_j and the bounded sign correction proves both stated limiting inequalities. It also proves that, starting from a tail of size (log n)^A with fixed A, each strict increase forces its remaining population three ranks later down by a factor O_A(log log n/log n), unless it was already bounded.

## A cubic conductance on the actual signed matrices

Assign weight 1/2 to each right rotation and weight 1 to each right translation. Each matrix has total weight three. For every even n≥4 and d≥3, the total inward conductance from signed rank d is at least g_d.

A deficient vertex has no decreasing translation and exactly one decreasing rotation. Its two rotation endpoints are antipodal. Bipartiteness puts them at d−1 and d+1. The lower one is a positive pure shear T^k with |k|_n=d−1, and the higher one is −T^k. At most two deficient vertices lie over these endpoints, so their deficit is at most one. Write k=ηk₀ with η=±1 and k₀=d−1≤n/2, choosing one sign at a midpoint. The sponsor −T^{η(k₀−1)} has height d: it is adjacent to the higher endpoint and has an explicit word of length k₀+1. Both its rotations have height d−1, since either is the pure shear T^{η(k₀−1)} followed by a rotation. Its translation toward −T^{η(k₀−2)} also has height d−1. Thus its inbound weight is at least two. Sponsors for distinct deficient exponents are distinct because k₀≥2. A sponsor is never deficient. This pays all losses.

If D≥5 and T=g_D,P=g_(D−1),PP=g_(D−2), the last weighted edge cut is exactly 3T, the preceding cut is 3(P−T), and the outward weight at rank D−2 is at most 2PP. Therefore 2PP≥3(P−T). In particular P≥3T implies PP≥P. This local allocation uses only the physical right generators and their original signed distances.

There is a stronger numerical consequence of the earlier optimal signed sector transport in structure/sharp-adjacent-growth/optimal-signed-sector-at-even-levels.md. Let Q_i be the coefficients of the signed sphere polynomial divided by (1+X). Its theorem gives Q_d≤F_(d+1)Q_(d−1)/F_d at d≥3. Since Q_(D−1)=T, Q_(D−2)=P−T, and Q_(D−3)=PP−P+T,

    P ≥ (1+F_(D−1)/F_D)T,
    PP ≥ (1+F_(D−2)/F_(D−1))(P−T).

Consequently (1+F_(D−1)/F_(D−2))T actual penultimate witnesses suffice for the original penultimate nonrise. If PP<P then P<(1+F_(D−1)/F_(D−2))T, which gives the terminal-population specialization stated at the start. The conductance allocation above independently explains why no accumulated pure-shear error is needed in the weaker factor-three criterion.

## Reproduction and scope

The independent replay check-collars.py uses the actual OMA generator convention and only the standard Python library; its raw result is collars-small.jsonl. Running python check-collars.py 28 independently constructs the signed and projective metrics at every even n=4…28, identifies all 338 deficient signed matrices among 63,552, verifies their sponsors, and checks the filled homology inequalities for all 3,714 true tail components. The stronger finite mixed-incidence inequality and its stability are proved in mixed-collars.md. The resulting exact superlogarithmic signed descent theorem is in squared-logarithmic-tail.md. The larger exercise using actual terminal matrices, including the two genuine contracted triangles, is recorded in contacts.md. These calculations test the original metric. They do not replace the uniform arguments or claim to settle unimodality.
