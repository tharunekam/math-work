# General tight-hyperplane containment and packing census

Conditional Q=428 (8,4,20,5) ternary translation model only, not a solution of MO 460505. Frozen 29 pair-host representatives: 54459a617cbc2bedb6464336c6c930224752b8bf, four-classes.json at ec7891380c538fa3fcffee8bdfa25b270c2860b8 (Git blob 6a6fbb793a6991a099b3a115264314087b29f12f, SHA256 bd69c4c03b71bd22e81bac4fac0a4e942737d45d8e76d32f5341f6276e382fbc). Assumptions and previous six exclusions: ../PROOF.md, c4cbddafb169dd3e7ec63b14b70a6fad748b62c2; ten small all-A pencils: ../next-tight-pencil/PROOF.md, 63a37102769820464888f61e3fa45b885a83dae9. The branch head observed before this calculation was 219f4c71490398815b5474f423dc0cb6bf64c7a6.

## Necessary point and host domains

Use the established model of 109 three-dimensional vector hosts in F3^7, with four shorts and nine nonshorts per host. Shorts form a cap, nonshorts have unique owner, and hosts intersect in at most one common short. The weight-12 anchor p belongs to 37 hosts and every other short belongs to exactly one anchor host. Every residual host contains four positive nonanchor shorts. There are five universal positives A, eight L, four Y, twenty T, ten fixed pair-A hosts, forty single-A hosts (eight per A), and twenty-two no-A hosts. No-A hosts contain no L; each Y has one no-A incidence and each T has 4+q where q is its pair-host multiplicity. The frozen rows fix the twenty known positives K, including three T; seventeen T remain.

Write e(x,y) for both nonshort endpoints [x+y],[x-y] on the projective line of distinct shorts and E(x) for the union of e(a,x) over a in A distinct from x. Let H0 be the union of fixed pair hosts, F their nonshorts union E(K), and C(K) all pair secant endpoints of K. As before, p must avoid K,H0,C(K), and P0=e(p,K) must avoid H0,F. A new T point t avoids K,H0,C(K),p,P0; E(t) avoids H0,F,P0 and e(p,t) avoids H0,F,K. These are necessary tests. Two actual new T have disjoint thirteen-point footprints {t} union E(t) union e(p,t): shorts cannot equal nonshorts, anchor ownership cannot coincide with residual ownership, secants through the same A cannot collide by the cap, and a collision of endpoints through different A forces a fixed pair-A host to contain a new T.

For every (row,p), check all 364 projective hyperplanes D containing p. The present census covers exactly those for which the necessary additional T domain inside D has at most 30 points. Every actual inside set S has at most seventeen members and satisfies cap of K union {p} union S and pairwise footprint disjointness. C++ enumerates these sets by increasing indices, tracking the previous secant endpoints and used footprints. Independent Python builds the pair compatibility graph first, then checks new-point triple collinearity in its clique search. Neither requires existence of an exterior completion.

## Projection capacity with compulsory exterior secants

Put alpha=|A intersect D|, n=|S|. In V/<p> the 37 anchor hosts give pairwise disjoint projective lines, and D/<p> has 121 projective points. If a_D anchor hosts are contained in D, their union occupies 37+3a_D points there. Each residual nonshort projects outside that union, since an anchor host is the full preimage of its quotient line. A quotient point has three projective lifts outside p.

For a proposed collection of new contained residual hosts let R be (F intersect D) union (E(S) intersect D) union their nonshorts; write b=|projection(R)|. For each of the other 17-n T outside D and each universal a outside D, exactly one of [a+t],[a-t] lies in D (their nonzero form values agree up to sign in F3). For a inside D neither lies in D. The (5-alpha)(17-n) compulsory exterior secant endpoints are distinct and outside R: a collision with another compulsory endpoint violates the cap or the established pair-host ownership; collision with a contained residual host would force it to contain t outside D. For any actual collection this gives

    b_min = max(b, ceil((|R|+(5-alpha)(17-n))/3)).
    b_min <= 84,  a_D <= floor((84-b_min)/3).

In particular the projection must use only residual nonshorts inside D. An initial C++ prototype included outside-D endpoints of inside T in the four-A cases. Independent replay detected the discrepancy; the final corrected versions intersect E(S) with D and agree exactly. The erroneous prototype results are discarded.

## Exact host count and exhaustive compatible packing

Count incidences in D: 4*109+9c_D=364+3W_D, giving c_D=(W_D-24)/3 contained hosts in total. W_D=12+4|A in D|+|L in D|+2|Y in D|+3|known T in D|+3n. Let f_D be the number of fixed contained pair hosts. For the complete set of r additional contained residual hosts, require r+f_D<=c_D<=r+f_D+a_max, where a_max is the projection bound.

For a in A let s_a count its known non-A positives inside D not already used by its pair hosts, plus n. Its eight single-A hosts partition these neighbours. If a in D, contained hosts supply three, crossing hosts at most one because their intersection line already contains a. Hence the contained count satisfies

    max(0,ceil((s_a-8)/2)) <= r_a <= min(8,floor(s_a/3)).

If a outside D, all eight cross, each with at most two shorts in D, so s_a<=16 and r_a=0. Let s_0 be the known no-A incidences in D plus 4n. The 22 no-A hosts satisfy

    max(0,ceil((s_0-44)/2)) <= r_0 <= min(22,floor(s_0/4)).

Enumerate all four-point cap rosters spanning vector three-spaces in D from K and the inside T candidates. Each has at most one A, no L if no A, its exact known short roster, intersection at most a common short with every fixed host, and avoids p and P0. A compulsory A-x endpoint in the host requires both a,x in its short roster. For every candidate t inside D mark it required if in the roster, and forbidden if it would be a nonshort there, its anchor endpoints touch the host, or one of its compulsory residual endpoints touches it without the required pair. These are necessary constraints on actual contained residual hosts, not a completion criterion.

Given S, retain compatible rosters with admissible kind and projection count. Reject if the number of available rosters cannot meet the total or individual lower bounds. Otherwise search for a mutually compatible subset of rosters obeying every kind upper/lower bound and the total host condition using the accumulated residual nonshort set. Intersections must be at most a common short. At a search node the projection upper bound a_max can only decrease; r+m+f_D+a_max<c_D with m remaining candidates proves impossibility. A deficient kind with too few candidates also proves impossibility. C++ uses increasing roster indices and adjacency-list intersection; Python branches on any deficient kind first (or an arbitrary candidate otherwise), with bitmask include/exclude. Every feasible complete roster set must choose some vertex of any deficient kind, so both recursions are exhaustive. A successful relaxed packing is not a geometry. No cutoffs are used in the final census.

## Executed results

279 hyperplane cases, 253 distinct row-anchor combinations, 1,769,504 cap/footprint-compatible inside sets. Of these, 407,368 fail projection capacity, 1,300,480 fail host count/availability, 11,170 fail exact compatible-host packing, and 50,486 survive as necessary inside sets. The six earlier excluded anchors are reproduced, not counted as new. In the ten previous small all-A pencils the stronger packing test removes eight of 54 old masks, retaining 46.

263 additional hyperplanes cover 237 row-anchor combinations: 184 contain exactly four A, 79 contain all five. The maximum possible number of additional T inside D over the necessary survivors is 0 in 2 cases, 1 in 34, 2 in 162, 3 in 52, and 4 in 13. In particular row 11, p=2017, form=81 and row 14, p=1447, form=1216 have only the empty inside subset (each has 15 candidates and 478 cap-compatible subsets; 170 projection rejections and 307 host-count rejections). Every other new case forces at least thirteen of seventeen new T outside D. No new entire anchor is excluded by this census alone.

Both implementations agree on every one of the 279 normalized scientific records AND on the complete sorted lists of all 50,486 survivor masks, byte-for-byte. Coordinates are canonical projective base-3 labels, least significant coordinate first, first nonzero digit normalized to one. Row indices are zero-based; mask bits index the increasing list of candidate labels in D. Hyperplanes are identified by their nonzero normalized linear form.

## Reproduction receipt

Python 3.13.5, NumPy 2.3.5, GCC 14.2.0. Source SHA256: general_tight.cpp 0699c76caf90ec2b84efa73bf46e9e76ffd96c52c7070fa7ff4be4d3bb8b6135 (Git blob ae737d92c5fa7ccd0f62eddb51c00a5d92282822); general_tight.py 3c889afad27588f547b5b0bf3884f4e0ee826b1c0950f200fff8bceb72a114b0 (Git blob d5c8901c17919d9c5e28bdedcfbd2a9cb38cb181). Frozen input conversion: output row count, then one line per row L+Y+K+flattened ten rosters; SHA256 e03f12aa6168ce162b2b5767d2b346e835630cf4f30930ca0770605e9bc85a0f. Compile with g++ -O3 -std=gnu++17 general_tight.cpp -o general_tight; execute ./general_tight 30 < quotient-input.txt > cpp.log 2> cpp-masks.log. Execute Python general_tight.py FIRST LAST 30 for disjoint row ranges [0,4),[4,10),[10,17),[17,21),[21,22),[22,24),[24,29), concatenate stdout and stderr in order. Set OPENBLAS_NUM_THREADS=1. Compare first fifteen C++ stdout columns with Python stdout; compare full stderr. Both comparisons exit zero.

Shared scientific stdout SHA256 14993d8f816b2c88c77cd1c318ab64c40876607df4d9eba79b704c84ec8c5e05 (Git blob 08374513f6dedc9fa1667dbd2118bc287f209149); shared full masks stderr SHA256 46939a3ceb12f0f218ec426a1ba09e2bfe6c49ee8a543cd8653b7ec655757fd9 (Git blob b219d5a2d069c019f1f5964910fcbd976a9b518b); raw C++ stdout SHA256 fa79a2cdf353e8050a880c40d4aa9838c87a1f4f7764eb14c3ec06920215c072 (last column counts 81,045 search nodes total). Scientific columns: row,p,form,domain size,initial projected forbidden count,alpha,roster count,compatible inside subsets,projection rejects,host count rejects,packing rejects,survivors,max inside size,max available rosters,FNV64 mask digest. One combined replay timed out partway through row 21; that row and remaining intervals were completed separately. No mathematical case deferred.

No new Lean acceptance, root proof or upstream submission. No signed Bose interval was reserved or searched; no ownership registry mutation.
