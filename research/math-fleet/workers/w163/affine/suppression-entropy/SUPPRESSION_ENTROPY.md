# Anchored 3-flat entropy obstruction to high-rank nonlinear lifts

Research continuation of ../partition-rank/PARTITION_RANK.md and ../collision-grid/EXACT_COLLISION_LAW.md. This is an analytic counting obstruction, not the root solution or a claim to adjudicated originality. Unlike the earlier partition/rank and degree bounds it applies to every graph and to entire high-entropy graph families.

## Exact local counts

Let V=F_2^m, N=2^m, m>=3. A graph g fully suppresses the old translation-invariant line template t if no affine plane has all four graph triangle parities equal to t of its direction. Normalize at any base vertex b by replacing g(x,y) by g(x,y)+g(b,x)+g(b,y). This is a switch preserving all graph triangle parities and setting the b-star to zero. A normalized graph has exactly 2^(N-1) unrestricted preimages (choose the old b-star independently).

On an affine 3-flat F with base b, the normalized graph has 21 edge bits between its seven nonbase vertices. There are exactly seven direction planes and fourteen affine planes. Let C(t|F) count normalized graphs that suppress every one of those planes. Then

    C_0 = 325311 if the 3-space direction syndrome is zero,
    C_1 = 321618 if the syndrome is nonzero.

The classification uses the prior affine/README.md identities: the seven line signs are compatible iff they belong to the four-dimensional image of f -> delta_line f. Simultaneous addition of f(x+y) to g (followed by normalization) and delta_line f to t preserves suppression. The syndrome map to the dual 3-space is surjective, since the seven line normals span the dual, with kernel precisely this 16-element image. GL(3,2) acts transitively on the seven nonzero syndrome values, so it suffices to count zero t and t=1 on any one line only.

The exact finite counts are independently certified in two ways in audit.js: (1) enumerate all 2^21 normalized graphs, compute the four face parities on each of fourteen planes, and record the forced template signs (or incompatible forces); (2) inclusion-exclusion over all 2^14 sets J of forbidden plane events. On each selected plane three face equations suffice because the fourth is the XOR of the first three. If the resulting affine linear system has rank r_J and is consistent it contributes (-1)^|J| 2^(21-r_J), otherwise zero. The full signed-rank histograms are printed by the audit, so the integers can be verified using only GF(2) elimination and integer powers. All 128 template counts independently agree with the syndrome partition.

## Universal anchored entropy bound

Let beta be the fraction of linear 3-spaces on which t has nonzero syndrome, and let M_t count all unrestricted graphs that fully suppress t. Then

    log2 M_t <= (N-1) + binom(N-1,2)/21 *
                 [(1-beta) log2 C_0 + beta log2 C_1].

Equivalently, for independent uniform graph bits the probability of complete suppression is at most

    2^(-binom(N-1,2) * [ (1-beta) log2(2^21/C_0)
                              + beta log2(2^21/C_1) ]/21).

The exponent per normalized edge is at least 0.1280257104 bits; nonzero syndrome strictly strengthens it.

Proof: if the family is empty the counting statement is immediate. Otherwise choose its uniform random graph and normalize at b. Because the family is closed under arbitrary vertex switching, the normalized graph is uniform on the corresponding normalized family, with entropy log2 M_t-(N-1). For every linear 3-space W, restrict to the 21 nonbase edges of b+W. The entropy is at most log2 C_i for its syndrome type i. Each unordered nonbase pair x,y is contained in precisely lambda=2^(m-2)-1 such 3-spaces: its two independent differences x+b,y+b span a 2-space, and the third direction is a nonzero coset in the quotient. Consequently the number of 3-spaces times 21 equals lambda binom(N-1,2). Apply Shearer's inequality to this exact uniform cover. For completeness: order the normalized edge coordinates; in the chain-rule expansion of each local entropy the conditioning uses a subset of the full set of earlier coordinates. Conditioning on fewer coordinates cannot reduce entropy. Summing over the cover counts every full-chain conditional entropy lambda times, proving the bound. This is the standard Shearer counting method, attributed to Chung, Graham, Frankl and Shearer (see https://doi.org/10.1109/TIT.2010.2046253).

For m=3 this bound is an equality (one covering 3-space). It improves the simple affine-2-plane cover bound substantially: that gives a deficit only log2(8/7)/6 per unrestricted edge. The normalization at a common anchor is essential to the sharper rate; the unanchored affine 3-flat cover gives deficit only log2(2^21/C_i)/28 per edge.

If t has no internally compatible k-set, d=ceil(log2 k)<=m and k>=4, every d-space contains a 3-space with nonzero syndrome. Indeed if all its 3-space syndromes vanish, all affinely independent tetrahedra have zero parity and all dependent tetrahedra do too, since a binary affine plane has constant t. This makes its 2^d vertices internally compatible. For d>=3 double count 3-spaces in a uniform d-space, yielding beta >= 1/[d choose 3]_2. For d=2 the old cap k<=4 is impossible, since every affine plane is compatible. Thus the syndrome-dependent part of the entropy penalty is genuinely present in the relevant case.

## Robust bound for partial suppression

Let F_sigma be the unrestricted graphs for which the fraction of surviving affine planes is at most sigma, and suppose F_sigma is nonempty. Put

    q = 1 - [(1-beta) C_0 + beta C_1]/2^21.

For 14 sigma < q, the same method proves

    log2 |F_sigma| <= (N-1) + binom(N-1,2) *
                          [1 - D_2(14 sigma || q)/21],

where D_2(p||q)=p log2(p/q)+(1-p)log2((1-p)/(1-q)) is binary relative entropy (with 0 log 0 = 0). Without this restriction the trivial entropy bound applies.

Proof: choose g uniformly from F_sigma. For each base b and 3-space W let p_bW be the probability that b+W contains at least one surviving plane. A uniform random affine 3-flat and a uniformly chosen one of its fourteen planes yield a globally uniform affine plane (affine transitivity), so averaging p_bW over b,W gives p_bar <=14 sigma. Each normalized restriction has 21 bits. Under the uniform reference law on those bits, the event of a surviving plane has probability q_i=1-C_i/2^21. By the log-sum inequality applied separately to this event and its complement, the deficit 21-H of the actual restriction is at least D_2(p_bW||q_i). Apply the anchored Shearer cover for every b (the normalized family is uniform because F_sigma is switch-invariant), then average over b. Joint convexity of binary relative entropy follows from the log-sum inequality, giving mean deficit at least D_2(p_bar||q). Since p_bar<=14 sigma<q, this is at least D_2(14 sigma||q), because the derivative in p is log2(p(1-q)/(q(1-p)))<0 below q. This proves the robust bound.

In particular any graph ensemble whose entropy exceeds this upper bound cannot be supported on uniformly low-survival graphs, irrespective of Boolean degree or adjacency rank. Uniform graphs have exponentially small probability (in N^2) of such suppression. This is an obstruction to high-entropy nonlinear construction schemes, not an impossibility theorem for a specifically engineered low-entropy graph.

## Limit and next step

The entropy bound does not force M_t=0, even when beta is large. The finite local counts are exact but do not decide the asymptotic Ramsey comparison. The next useful route is to quantify additional constraints across overlapping 3-flats or construct low-entropy high-rank families that satisfy them. Avoid repeating simple independent-edge first-moment reasoning. No stock root checker, no upstream claim. The Lean companion contains local Boolean identities and a tiny exact count; it does NOT kernel-formalize the 21-bit enumeration or the entropy theorem.

Audit receipt:

{"normalizedGraphs":2097152,"templateCases":128,"planeTests":29360128,"feasibleForSomeTemplate":1678272,"cayleyImage":16,"compatibleCount":325311,"incompatibleCount":321618,"inclusionExclusionSubsets":32768,"histograms":{"0":{"consistent":16384,"hist":[1,0,0,-14,0,0,91,0,0,-364,0,56,945,0,-840,-1114,1176,987,-1169,126,168,-49],"count":325311},"1":{"consistent":6767,"hist":[1,0,0,-14,0,0,91,0,0,-364,0,24,945,0,-424,-1154,408,727,-57,-306,140,-38],"count":321618}},"coverageChecks":14}
