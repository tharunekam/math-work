# The 760 score at sixteen colours is impossible

The finite ordinary censuses and exact fourteen-colour score bound are as in the neighbouring results. A sixteen-colour template exceeding 5/9 can only have E=334 ordinary triples and A=91 or 92 directed pairs. We exclude A=92. Thus the sole score above 5/9 still possible is 759, at exactly 334 ordinary triples and 91 directions.

## Fourteen-colour pair deletions

On fourteen colours one also has E+A≤287. For E≤216 the tangent binom(d,2)≥5d−15 at integral d gives E+5A≤574, hence 5(E+A)≤574+4·216=1438. At E=217 the new incident-fork argument in ../../uniform-fourteen/score505-at-217.md gives A≤70. At E=218,219,220 use 2E+A≤505. Define the deficit of each two-colour deletion by δᵢⱼ=287−Eᵢⱼ−Aᵢⱼ≥0. With sixteen colours, each ordinary triple survives 78 pair deletions and each arc survives 91. Their total deficit is 120·287−78·334−91·92=16.

For a vertex i write bᵢ for its blank degree, Dᵢ for its ordinary degree, and dᵢ=6+uᵢ for its outdegree. There are 28 blank edges. Let h count missing ordinary triples without a fork, and hᵢ count these triples at i. The identities are

* Σuᵢ=−4 and Σuᵢ²=16−2h, so 0≤h≤6.
* Dᵢ=45+5bᵢ−uᵢ(uᵢ+1)/2−Σ(j→i)uⱼ−hᵢ.
* Dᵢ≥61, and bᵢ≤1+2(Dᵢ−61), by the fifteen-colour deletions in ../residual-334.md.

The total negative deviation is at most ten since Σ|u|≤Σu²≤16. The ordinary degree identity gives Dᵢ≤55+5bᵢ. It follows that bᵢ≥2, and hence Dᵢ≥62 by the last displayed bound. Put sᵢ=Dᵢ−62; then Σsᵢ=10. Summing the pair deficits incident to i gives

`Tᵢ = 15·287−12(272−sᵢ)−13(77+bᵢ) = 40+12sᵢ−13bᵢ.`

Set qᵢ=3+sᵢ−bᵢ. Then Tᵢ=1−sᵢ+13qᵢ and 0≤Tᵢ≤16. Since 0≤sᵢ≤10 this implies qᵢ∈{0,1}, and Σqᵢ=2. For qᵢ=0 we have sᵢ≤1.

The ordinary degree identity simplifies to
`4bᵢ=14+qᵢ+uᵢ(uᵢ+1)/2+Σ(j→i)uⱼ+hᵢ.`
The nonnegative integers uⱼ(uⱼ+1)/2 sum to 6−h and individually dominate uⱼ. Therefore 4bᵢ≤20+qᵢ−(h−hᵢ), so bᵢ≤5.

## Covers of the exceptional triples

For any point set C meeting every exceptional triple, the remaining blank graph has at most 16−|C| edges by the fork-cover pseudoforest theorem. Thus Σ(i∈C)(bᵢ−1)−e_blank(C)≥12. A vertex with bᵢ=5 meets all but at most one exceptional triple by the preceding bound. That vertex and one point of the remaining triple would cover everything at cost at most eight. Therefore every bᵢ≤4. Any cover now has at least four points, and every four-point cover consists entirely of vertices of blank degree four. In particular h≥4.

If h=4, the triples must be disjoint; an intersecting pair would give a cover of at most three points. Every choice of one vertex in each of the four triples is a four-cover, so all twelve vertices on the triples would have b=4. The total of the blank degrees is 56 and the other four have degree at least two. This forces four vertices of blank degree two. Such a vertex has q=3+s−2≥1, yet only two vertices have q=1. Thus h≥5.

At h≥5 the total negative deviation is at most five, since Σ|u|≤Σu²≤6 and Σu=−4. Then Dᵢ≥62 implies bᵢ≥3 using its degree identity. Exactly eight vertices have blank degree three and eight have blank degree four. Call the latter eight high.

## Five exceptional triples

If two exceptions intersect, their common vertex together with one arbitrarily chosen point of each of the other three triples is a cover of at most four points. Every point on those other three triples must be high. Those triples must be mutually disjoint; a second intersection on distinct triples would give a cover with at most three points. They would require nine high vertices. Hence the five exceptions are pairwise disjoint.

Selecting one point on each triple gives a cover with cost at most ten plus the number of selected high points. Every such choice needs at least two high points, so at least two whole triples consist of high points. There are exactly two, since only eight high points exist. In a selection using one high point from each of these two and a low point from each remaining triple the cost is exactly twelve, so it spans no blank pair. Varying the selection shows that the six high points on the two full triples have no blank pairs between the full triples or to any low point in the three mixed triples. They need at least 6·4−2·6=12 blank incidences outside their own triples. The two high points outside them support at most eight such incidences. There is only one point outside all five triples; if low it supports at most three more. Even eleven does not suffice.

## Six exceptional triples

Here Σu²=4 with Σu=−4, so four deviations are −1 and all others zero. For a high vertex i the pointwise identity gives hᵢ≥2−qᵢ, so at least fourteen of the eighteen exceptional incidences occur on the eight high vertices.

The bundled deterministic checker generates all six-triple systems on at most sixteen points up to isomorphism of points and reordering of triples. It represents each used point by the bit mask of its incident triples. To extend a system it chooses any three points out of sixteen, identifying choices with identical incidence types. It canonicalizes the resulting multiset under all edge permutations consistent with invariants, and discards duplicate triples. Necessary cuts require a possible four-point minimum cover and at least fourteen final incidences in the eight largest point degrees. These leave 78 uncoloured systems. For each system assign blank degrees 3 and 4 with eight of each, up to permutations of points of equal incidence type. A finite subset-union dynamic program computes the smallest sum of bᵢ−1 over a cover. None of the 75,214 resulting assignments reaches twelve. All search levels and counts are reproduced by `node check.cjs`.

A separate orbit-stabilizer verifier takes all 4,277 unlabelled six-triple systems on sixteen points, checks that their canonical keys are distinct using all 720 edge permutations, and counts all 41,698,891,230,360 labelled systems, exactly binomial(560,6). The only inputs to the verifier are these representatives. It checks the four-point covering restriction directly by testing all triples and all quadruples of points. For each of the 78 types allowing a minimum cover of at least four and supporting fourteen incidences on eight points, the union of the four-point covers contains at least ten distinct points. All of those points would have to be high. Run `node audit-all-types.cjs` to reproduce this independent contradiction.

The fourteen-colour premise is now independently enumerated, and the separate ordinary sixteen-colour census premises are recorded in the parent directory. The shape search is an external finite computation. The full Turán-density problem and the remaining sixteen-colour score 759 are open in this run.
