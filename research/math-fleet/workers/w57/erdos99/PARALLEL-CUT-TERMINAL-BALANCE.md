# Parallel contact partitions: terminal balance without a projection hypothesis

2026-12-11 UTC; w57 generation 3, w57-erdos99-20261205. Written mathematical proof, not independently reviewed or Lean checked. Inputs: original-coordinate full-cardinality minimal core and component reduction in FULL-CARDINALITY-MINIMAL-CORE-FACE-BUDGET.md and COORDINATED-PURE-CUT-ROTATIONS.md (11e3d19904fedeb15438923c4da725d618d2a767); previous tangent cancellation (8fb5c66a48832423c2d6a9bbc65eef3d721849d7); original diameter-vector separation in the former and original centered midpoint estimate (f901f5e885084179b25cbfaa198133f00beb20a2). This note removes the positive longitudinal projection assumption for exactly parallel partitions.

## 1. A directed diameter graph must be strongly connected

Let H be the minimal original-coordinate core used in the preceding notes, with connected unit graph and the full-cardinality slack-realization property. Partition H into b>=2 nonempty blocks, such that every original unit edge joining different blocks is parallel to a fixed unit vector u (either orientation). Write v=Ju. Construct a directed multigraph Q on the blocks. For an original diameter edge p,q in distinct blocks i,j, orient its arc i->j if (q-p) dot v>0, j->i if (q-p) dot v<0, and include both arcs in case of equality. Ignore loops.

Claim: Q is strongly connected, even when some crossing diameter vectors have negative longitudinal projection along the oriented contact direction.

If not, its finite condensation DAG admits a nonconstant real function b_i nonincreasing along every arc (for example minus a topological ordering). In particular the values agree at both ends of every axial diameter arc. Translate each block i by t b_i v. A crossing original contact has squared length 1+t^2(b_i-b_j)^2, because its displacement vector is parallel to u; it strictly lengthens iff the block values differ. Noncrossing contacts do not change. For an original diameter pair with w=q-p, its squared length change is

    2t (w dot v)(b_j-b_i)+t^2(b_j-b_i)^2.

If b_j=b_i it is untouched; otherwise the arc inequality is strict in the linear coefficient, because w dot v cannot be zero. Thus for a common sufficiently small t>0 all affected diameter pairs strictly shorten and none lengthens. Nonactive pairs remain strict by finiteness. This uses no lower bound on w dot u and no second-order longitudinal contraction.

Apply the block translation within an arbitrarily close full-cardinality slack realization fixing H, taking t small relative to the strict margins of all outside pairs. Either the full configuration now has smaller diameter, or it remains a global optimizer. At least one original contact changes, because the unit graph of H is connected and b is nonconstant. The new unit components lie in the level sets of b, and each underwent a single common translation. By the previous component-translation and dilation reduction, fix the unique diameter-spanning unit component C in its translated position, slacken all pairs involving outside labels, then translate back by the common displacement of C. This makes the fixed original proper subset C satisfy the full-cardinality slack-realization property, contradicting minimality of H. C is independent of the chosen sufficiently small t, because the contact graph after motion depends only on equality of block values and no new unit edge arises. This proves the claim.

Consequences: every block has both an incoming and an outgoing arc to a different block. Every nontrivial union of blocks has diameter arcs in both directions across its boundary. In particular for r nested parallel pure cuts whose r+1 bands are nonempty, the diameter graph on these bands must be strongly connected. This is stronger than an incidence rank test; it works also for arbitrary nonnested partitions with parallel crossing contacts. It does not assert that the diameter graph on individual terminals is strongly connected.

## 2. Terminal balance away from a small axial exceptional set

Use centered coordinates in which every original diameter midpoint has norm at most M (the earlier written estimate permits M=11 D^(2/3) for D>=1600). Fix a unit tangent v and any epsilon>=0 such that lambda=(4M+epsilon D)/D<1. Classify terminals as upper if p dot v>M+epsilon D/2, lower if p dot v<-(M+epsilon D/2), and exceptional otherwise.

For an exceptional terminal p and any incident diameter vector w=q-p we have |w dot v| <= 2(M+|p dot v|) <= 4M+epsilon D. The oriented diameter displacement separation >=1 implies that there are at most floor(2D arcsin(lambda))+1 such UNORIENTED diameter edges: orient each so w dot u>0 and use the radius-D angular arc of width 2 arcsin(lambda). Every exceptional terminal is an endpoint of at least one such edge, so at most

    B=2(floor(2D arcsin(lambda))+1)

exceptional terminals occur. In the regime epsilon=O(1/D) and M=11 D^(2/3), B=O(D^(2/3)) as D grows. This is a conditional use of the prior written midpoint estimate.

For exactly parallel crossing contacts, an upper terminal has every outward incident diameter vector with negative v-component, and a lower terminal has every such vector with positive v-component. Therefore, by strong connectivity, every block containing no exceptional terminal must contain BOTH an upper and a lower terminal. In particular b<=B+min(N_upper,N_lower), where N_upper and N_lower count distinct terminals in H. The statement counts all blocks, not only the ones near the grid center, and also excludes terminal-free blocks. For r+1 nonempty bands, r+1<=B+min(N_upper,N_lower).

## 3. Near-parallel nested cuts: one-sided angular-order obstruction

Suppose r>=2 nested nontrivial pure cuts have disjoint contact-edge sets, with sides ordered L to R and unit crossing vectors u_j from L_j to R_j. Assume their angles phi_j relative to a common direction u all lie in [-alpha,alpha] for 0<=alpha<pi/4. Let v=Ju. For each consecutive nonempty band B_j between cuts j and j+1, every crossing contact entering B_j is u_j, and every crossing contact leaving B_j is u_(j+1); this follows from nesting and edge-disjointness (an edge cannot skip a band). Other blocks remain fixed.

Set theta=(phi_j+phi_(j+1))/2, and let v_mid be the tangent perpendicular to the midpoint unit direction. If phi_j<=phi_(j+1), z=-v_mid satisfies u_j dot z>=0 and u_(j+1) dot z<=0, by the sine signs; if phi_j>=phi_(j+1), z=+v_mid does so. Equality of directions allows BOTH choices. Each changed contact therefore strictly lengthens under translation t z of B_j (the squared-length change is a nonnegative linear term plus t^2). Every contact internal to B_j or its complement is unchanged.

If all diameter terminals in B_j are upper, with exceptional threshold M+alpha D/2, then for each crossing diameter vector w=q-p from p in B_j we have w dot v<-alpha D. Since |v_mid-v|<=alpha, w dot(-v_mid)>0. Thus translating B_j by -t v_mid strictly shortens every crossing diameter. Analogously all-lower bands permit translation +t v_mid. A terminal-free band permits either contact-admissible translation because it has no crossing diameter. The preceding minimal-core argument applies verbatim; deleting the contacts crossing the band separates it from its complement, and every resulting component underwent a common translation.

Consequently:
* A terminal-free interior band is impossible.
* If phi_j<=phi_(j+1), the band contains a lower OR exceptional terminal.
* If phi_j>=phi_(j+1), the band contains an upper OR exceptional terminal.
* At equality, an exceptional-free band contains both.

With alpha=10/D there are only O(D^(2/3)) exceptional bands, by section 2. Thus if r is linear in D, every other interior band has a terminal of the sign forced by the angular order. If N_upstep and N_downstep count nondecreasing and nonincreasing successive direction pairs, respectively (equal pairs counted in both), then N_upstep<=N_lower+B and N_downstep<=N_upper+B. In particular a family with all its bands supported on one side of the v-equator, except o(D) exceptional bands, must have the corresponding strict monotone angular order on all other consecutive pairs. No lower bound on longitudinal crossing diameter projections is used.

## Scope

These are necessary conditions on actual original-coordinate minimal-core partitions, conditional in section 3 on nested near-parallel exterior-to-exterior pure cuts and in sections 2-3 on the prior midpoint estimate. They do not establish that a macroscopic near-rhombus patch yields a sufficiently large family of such nested cuts with impossible terminal balance, nor exclude off-core matching edges. The strict monotone angular alternative is not itself contradictory: arbitrarily many distinct angles may fit into a narrow interval. No unrestricted triangle, independent mathematical review, or native Lean acceptance is claimed. Next test: combine the sign constraints with the actual exterior terminal order and the pairwise crossing property of diameter chords, or prove that a large near-grid forces too many bands supported on only one side.
