# Approximate additive-product path packing and obstruction to density-preserving replicated grafts

Written mathematical theorem, not a Lean certificate. This studies a possible way around the prefix-graft dilation loss: replicate an input row across a whole residue codebook with bounded integer corrections. It also applies to arbitrary approximate two-factor additive descriptions of critical-size sets. The two factor codebooks need not be B3, disjoint, or uniformly distributed.

## Finite path theorem (integer arithmetic, parallel edges allowed)

Let F be a finite subset of an integer B3 set, and let U,V be finite nonempty sets of integers with cardinalities m,n. Assign each x in F to a pair (u_x,v_x) in U×V satisfying |x-u_x-v_x|<=W, for integer W>=0. Write E=|F|. Regard the assigned points as distinct edges of a bipartite multigraph, with multiplicities l_uv, degrees d_u,d_v and maximum multiplicity L. Each pair carries at most L distinct points; the elementary B3 interval packing also gives L<= (6(6W+1))^(1/3) since its points lie in an interval of length 2W. For E=0 all estimates are trivial.

The number T of ordered three-edge paths with different vertices on each side is exactly

    T = sum_(u,v) l_uv (d_u-l_uv)(d_v-l_uv).

Every such path has edges x1=(u1,v1), x2=(u2,v1), x3=(u2,v2) with u1!=u2 and v1!=v2. Its proper signed value x1-x2+x3 lies in u1+v2+[-3W,3W]. All these values are different globally, not just for each endpoint pair. Indeed B3 determines the negative entry and the unordered positive pair of a proper signed triple. Here the three points are distinct, and knowing the middle edge and the positive pair uniquely determines their order starting at the left vertex (the first shares the middle's right endpoint and the last its left endpoint). Consequently,

    T <= |U+V+[-3W,3W]| <= (6W+1)mn.                    (1)

If E>=8L max(m,n), iteratively remove vertices on the left of degree less than E/(4m) and on the right of degree less than E/(4n). Fewer than E/2 edges are removed, since each vertex is removed at most once. In the remaining multigraph, d_u-l_uv>=E/(8m), d_v-l_uv>=E/(8n) at each edge. Thus T>=E^3/(128mn) in the original graph. Without any degree hypothesis we obtain

    E <= 8L max(m,n) + [128mn |U+V+[-3W,3W]|]^(1/3)
      <= 8L max(m,n) + [128(6W+1)(mn)^2]^(1/3).         (2)

The sumset version can be much stronger than the product bound if the endpoint sumset has small expansion. No independence or no-carry assumption is involved.

When W=0, L<=1 and (1) is the usual simple bipartite length-three path bound, because a C4 or C6 would give a nontrivial two- or three-sum equality. Conversely, for factors in a direct product for which the sum of three edges determines the two endpoint multisets (e.g. separate superincreasing digit groups with no carries), girth at least eight is sufficient for the B3 property: cancel common edges in any alleged collision. The remaining red and blue multisets have equal degrees at each vertex; orient the red edges left-to-right and blue right-to-left. A nonempty balanced directed graph has a directed cycle, which alternates colors and has length at most six. A length-two cycle would be a common edge, already cancelled. This covers repeated summands. It identifies the exact product obstruction with short alternating cycles, rather than only the C4/Sidon rectangle restriction.

## Old-prefix amplification in one coordinate

Suppose F is disjoint from a nonempty old anchor set P contained in the same B3 set and in [0,H]. Fix a right vertex v and two distinct incident points x<y. Then y-x differs from u_y-u_x by at most 2W. For every a in P the signed label y-x+a is globally injective in the triple (x,y,a), by B3 and disjointness. In particular pairs in distinct columns cannot duplicate one another; each point was assigned once. There are at most m^2 choices of the ordered center u_y-u_x and at most 4W+H+1 possible integer labels for each center. Hence

    |P| sum_v binom(d_v,2) <= m^2 (4W+H+1).            (3)

This also handles parallel edges (center zero). The analogous row inequality exchanges m,n. In particular, using binom(d,2)>=d-1 for d>=1 and the sum-of-squares bound,

    E-n <= m^2(4W+H+1)/|P|,
    (E^2/n-E)/2 <= m^2(4W+H+1)/|P|.                 (4)

For W=0 one can sharpen the first bound to E<=n+binom(m,2) by ordinary unique positive differences alone: each unordered distinct pair of left values can occur together in at most one column. There are no parallel edges in this case.

Now suppose A has positive lower cubic density, and F lies in a late shell [eta N,N], with m,n and W allowed to depend on N. Take H=max(W,H0) where H0 is a fixed sufficiently large lower-density threshold, provided H<eta N. Then |P|>=c H^(1/3), and (3)-(4) give

    E-n <= C m^2(W+1)^(2/3),
    E^2/n-E <= 2C m^2(W+1)^(2/3).                    (5)

If E>=kappa mn and E>=2n, these imply n <= (4C/kappa^2)(W+1)^(2/3), independent of m. Similarly E>=2m implies m <= (4C/kappa^2)(W+1)^(2/3). Thus positive grid occupancy with a genuine multiplicity gain over columns requires W=Omega(n^(3/2)), rather than merely the Omega(n) tolerance obtained from the B2 difference bound. This is an exact old-prefix amplification, not an assumption about residues or limiting measures.

## Consequences

* Balanced approximate additive factorization: let E>=c N^(1/3), m,n comparable to N^(1/6), and |x-u-v|<=W for every assigned point. Inequality (2), using L=O((W+1)^(1/3)), yields E=O((W+1)^(1/3)N^(2/9)). Thus W+1=Omega(N^(1/3)). At W=0 only O(N^(2/9)) points can be represented, even allowing arbitrary false positives in the product. More generally the same bound applies to every balanced cut of a multi-factor additive description, with U and V the distinct partial sums on its two sides. This quantifies the obstruction beyond exact C4-free digit rectangles.
* Replicated graft route: the previous rank-loss and residue-profile grafts pay dilation Q and retain essentially one copy of each input rank. One tempting improvement is to take a fixed residue codebook U (m>=2) and a long scaled input prefix V of n ranks, then place several copies of each input rank with bounded per-point offsets W, hoping to compensate the factor Q by m~Q^(1/3) independent copies. Inequality (4) proves E<=n+O_U,W(1), even without lower cubic density (use any one old anchor, or use B2 directly). The exact bound for W=0 is n+binom(m,2). Thus bounded-offset replication cannot improve the asymptotic number of output ranks over one per input column. If the resulting row were a critical B3 row and the copied ranks lay in late shells, (5) extends this to W=o(n^(3/2)) for fixed m. Any genuine fixed-factor gain requires errors of order n^(3/2) or larger. This closes a particular potential density-preserving product graft, not the general graft problem. Corrections depending more strongly on the input rank, or nonadditive couplings, are not excluded.

## Verification and provenance

Exact deterministic finite regression verify_approximate_product_paths.js, commit ef67aef1f7bdb0c167a4b1c190b2d8c506ae80c4, passed on 60 independently greedy B3 rows, 1227 graphs, 22503 proper signed path labels, 85104 anchored labels, 7281 capacity checks, and all 512 graphs on a 3-by-3 exact independent product for the C4/C6 characterization. These are finite checks, not a kernel verification. The generic proper-signed-triple injection is already in the desk's verified notes; the approximate multigraph path capacity, old-prefix amplification and replication consequence are written deductions. Classical girth bounds and exact product rectangle obstructions are not claimed as novel. Relative to DecomposableDigitCircuits, ApproximateDigitGrammars, CRTMaskCodeConcentration, ScatteredDigitInformation, RankLossPrefixGraft, and QuotientRemainderVariation, the specific new contribution is the approximate signed-path estimate with parallel edges and the quantitative old-anchor replication bound. Historical inventory was capped, so exhaustive novelty across all branch files is not certified.

Fresh STATE read and comparison showed 20 intervening commits since 1bcf13d9, including RecurrentSharpDiagonalWindows (read), newer finite frontier certificates, and a concurrent PrimitiveQuadDegree source modification. The desk is open and reports zero active agents. All four depth15 final range receipts were read: [80,9732), [9732,19385), [19385,29037), [29037,38690); the opening checkpoint is [0,80), 33,608,892 visits. The four range visits 1,420,726,015, 1,520,066,998, 952,479,364, 1,508,493,540 sum with the opening checkpoint to 5,435,374,809 and cover all 38,690 seeds. Identical source and binary hashes. Fresh job queries show all five original jobs 47496292885, all five strict replay jobs 47499924933, and positive witness job 47510630714 succeeded. The primitive-quartic run 47614334035 failed; current source has concurrent changes, no fresh passing kernel verdict claimed. The depth19 upper receipt is a distinct unrestricted witness 1817/1944 (not the conditional depth19 optimum); no global lower certificate inferred. No finite search was repeated.

Remaining gap: there is no theorem forcing a hypothetical critical B3 row into a two-factor additive product with small corrections or fixed-factor replication. The unrestricted Erdos41.erdos_41 remains open. No full proof/disproof, official submission, or new claim is made.
