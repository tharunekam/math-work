# Saturated four-dimensional sections: exterior weight obstruction

Scope: every regular elementary-abelian translation witness for (v,k,m)=(2187,3,27), with 112 short directions, 109 vector hosts and weights w=(d-1)/3 as in CAP-SECTIONS.md. No extra automorphism or Bose-root hypothesis. This is not the registered existence theorem.

**Theorem.** If a four-dimensional vector subspace U has weight 38, then:
1. Its 15 crossing-host secants induce a cubic graph on its ten shorts, isomorphic either to the pentagonal prism or the 10-vertex Möbius ladder. Each projective plane in U containing four shorts contains exactly two selected secants.
2. Every three-dimensional subspace of U has weight at most 32.
3. Every exterior short has weight at most three. In each five-dimensional extension E of U, there are at most two exterior shorts of weight two. If an exterior short of weight three occurs, all the other exterior shorts in E have weight at most one.
4. Every five-dimensional extension E has W(E)<=47. In particular a section of weight 48, 49, 50 or 51 cannot contain a four-space of weight 38.

## Saturation and the cubic graph

SMALL-SECTION-FULL-PACKING.md and SECANT-MATCHING.md give n=10, a=d=0, b=15, c=94 at weight 38. All 30 nonshort points of PG(U) are partitioned by the two-point footprints of the 15 crossing lines. Each of those lines is a secant of the ten-cap. Every other host meets U in a single short point, because the nonshort points have already been consumed. Thus every host contains a short in U.

The ten-cap has only one- and four-point plane sections (the elementary moment argument in SMALL-SECTION-FULL-PACKING.md). In a tangent plane with its unique short s, all 15 selected secants meet the plane once, and the twelve nonshort points are each counted exactly once. Therefore exactly three selected secants pass through s. This proves cubic degree at every short. In a four-short plane R, let b_R count its contained selected secants. The 15 selected lines contribute 15+3b_R incidences, which equal nine nonshort incidences plus 12 short incidences by cubic degree. Hence b_R=2. Its two selected secants share a short: disjoint endpoint pairs would be opposite secants of a quadrangle and intersect at a nonshort.

Each short of U has d>=3 and d=1 mod 3, so d>=4 and w>=1. A four-short plane omits six such weights and has W<=38-6=32. A tangent plane has W<=12.

For the graph classification, normalize four independent shorts to the coordinate axes (a ten-cap spans U since a projective plane cap has size at most four). Enumerate all 24 normalized ten-caps. Each perfect matching of the 30 nonshort points by secant footprints is enumerated by choosing the footprint covering a fixed uncovered point and recursing on its complement. The JS replay classifies each graph by its five squares, the five edges belonging to two squares, and the rim cycles after removing these edges. It checks the exact opposite-rung condition for the Möbius ladder and parallel-rung condition for the prism. The independent Python replay uses physical coordinates, a minimum-available-footprint pivot, and NetworkX graph isomorphism. Per normalized cap both count 144 prisms and 144 Möbius ladders: 6,912 labelled normalized matchings in total, not a count up to projective equivalence.

## Exterior pair capacity

Let t be any short outside U. Distinct hosts containing t cannot share any further short. As every host contains at least one of the ten shorts of U, we have d(t)<=10, whence w(t)<=3. If w(t)=3 then d(t)=10, every one of the ten pairs of t with a short of U is hosted, and t belongs to none of the 15 crossing hosts (each of those would consume two shorts of U instead of one).

In a fixed five-space E containing U, write points outside U as affine vectors t in F_3^4 in the chart with last coordinate 1. For distinct exterior shorts t,u, the direction delta=[u-t] is nonshort: otherwise their line contains three shorts. Every nonshort delta of the ten-cap is on exactly three secants of that cap, and the six endpoints are distinct. Indeed there are 13 projective planes through delta; each cap point belongs to four of them. If x are four-short planes and y tangent planes, x+y=13 and 4x+y=40, giving x=9. Counting cap pairs in those planes gives 54=45+3r, where r counts secants through delta (each such pair is counted four times, every other pair once). Thus r=3. The six endpoints are distinct by uniqueness of the line from delta to a cap point.

For a secant through delta with endpoints s,r, write u-t=alpha*s+beta*r for signs alpha,beta in {1,-1}, using arbitrary nonzero representatives of s,r. The cross secants (t,s) and (u,r) share the exterior nonshort t+alpha*s=u-beta*r. Likewise (t,r) and (u,s) share t+beta*r=u-alpha*s. These points are nonshort by the cap property. If both pairs of one such collision are hosted, their hosts must coincide, since the nonshort belongs to a unique host. That common host contains both exterior shorts and both internal shorts, hence is the crossing host with secant s,r. There are six collision clauses, one for each of the six distinct endpoints on the t side and one for each on the u side.

If w(t)=3, every cross pair on the t side is hosted and t is on no crossing host. Therefore all six corresponding pairs on the u side are absent. Every host through u consumes at least one of the ten internal shorts, so d(u)<=4 and w(u)<=1.

Now suppose w(t)=w(u)=2, so d(t)=d(u)=7. If t belongs to k_t crossing hosts then the number of distinct hosted internal shorts is exactly 7+k_t, and its missing-pair set M_t has size 3-k_t. The same holds for u.
* If no common crossing host exists, all six collision clauses must be resolved by a missing pair. They use distinct slots on each side, so 6<=|M_t|+|M_u|=6-k_t-k_u. Both k's are zero; exactly one slot is missing in each clause, and all missing slots occur in the six endpoints.
* If a common crossing host exists, its one internal secant can waive two clauses, but the other four must be resolved. Hence 4<=6-k_t-k_u and both k's are at least one. Both are exactly one.

If three weight-two exterior shorts existed, none could belong to a crossing host: otherwise every other such short would have to share its unique crossing host, which has only two exterior shorts in total. Thus all three have exactly seven hosted internal pairs, and their cross-secant footprints are pairwise disjoint.

## Exact three-center obstruction

Translate the affine chart to make the first weight-two exterior center zero, without changing its internal directions. For the other centers t,u let M_0,M_t,M_u be the three missing internal labels. For nonshort delta let F_delta be the set of six endpoints of its three secants, and f_delta the involution swapping the endpoints of each. In the absence of a common crossing host, the six distinct collision clauses force
    M_x subset F_[y-x],
    M_y = F_[y-x] minus f_[y-x](M_x).
This is necessary for disjoint footprints, since each collision has exactly one missing slot. The formula does not depend on the sign of delta.

The JS verifier enumerates all 24 normalized ten-caps, all 120 missing triples for center zero, and every nonzero physical offset for a second center. Exactly ten offsets per missing triple satisfy the transfer rule. For the 45 unordered pairs of offsets it checks the transfer rule between those centers. Across each normalized cap there are 1,200 offset candidates and 240 compatible pairs, all of the form t,-t. These are forbidden by the cap property, since the three affine centers 0,t,-t are collinear. Across all caps: 28,800 candidates, 5,760 compatible pairs, zero noncollinear triples.

The independent Python implementation constructs the actual two-point affine footprint {t+s,t-s} of each cross secant; it enumerates all seven-element sets of available disjoint footprints, and tests pairs by direct bitmask intersection. It does not implement the transfer rule or rely on the three-secant formula. It obtains exactly the same 24 rows and zero noncollinear triples. Within one center the ten footprints are disjoint, so summing their bitmasks is equivalent to union. A nonshort difference between centers ensures their short locations cannot lie in one another's footprints. A third weight-two exterior short is therefore impossible.

## Weight consequence for the five-space

Write e=|S intersect (E minus U)| and W=W(E). The preceding argument gives W-38<=e+2: either one weight-three point and all others at most one, or at most two weight-two points and all others at most one. For a five-space, every host meets it in dimension at least one. Let a,b,c count intersection dimensions three, two, one. From 3W=13a+4b+c-121 and a+b+c=109, we obtain W=4a+b-4. Short incidences satisfy n+3W<=4a+2b+c, where n=10+e. Substitution gives n<=113-2W-a, hence e<=103-2W-a. Consequently
    W-38 <= e+2 <=105-2W-a,
    3W <=143-a <=143,
    W <=47.
This is an integer bound and requires no geometric classification beyond the normalized finite enumeration.

## Reproducible receipts

All four programs executed successfully, with source blobs confirmed by connector read-back:
* ovoid-saturated-matchings.mjs: 7cad53f08ee739959c25554ca90f3feb8be46205 (a314886f58b3a4553c01cd5fc8e100fdec46b3dd), executed JS function.
* ovoid-saturated-independent.py: b1ed6e14374b8b376630acbbd5bb72f9ff2482dd (4b26470fd9efd679df2002244f4a7857734e378a), python + NetworkX, exit 0; SHA-256 c78cede65aabf886a0101b27e5ab876d7f4694e2473365ba7a39211bdaf3ed38.
* ovoid-exterior-weight-two.mjs: f7564574b71d2a000f18df49fc78eedc34366dae (29dffe26c03bc05e4a79f58fb03ce68deb36521e), executed JS function.
* ovoid-exterior-weight-two-independent.py: 1e4cef6cb477548d84ef94c0b056889e38e29563 (bf4ee048ce0951c581ff20fb0a27f032bc4a680c), standard library python, exit 0; SHA-256 829ce6c8049d43801cf9869ac714156c74da0ca55d3718acb74a9c1f00d230f7.

The two independent censuses are exact necessary conditions and do not assert that any of the surviving local packings can be extended. No Lean-kernel verdict, root solution, or upstream submission is claimed. No existing constructive interval is changed.

## Hyperplane consequence: at most fifteen contained hosts

Let D be a six-dimensional subspace containing the weight-38 four-space U. The four five-spaces E between U and D partition the projective points outside U in D. Summing the proved exterior inequality W(E)-38<=e(E)+2 over these four slices gives W(D)-38<=n(D)-10+8, hence W(D)<=n(D)+36. Write A for the number of hosts contained in D. The prior hyperplane identities give W(D)=24+3A and n(D)+7A<=146 (WEIGHTED-CAP-SECTIONS.md). Therefore 24+3A<=182-7A, so 10A<=158 and A<=15. In particular W(D)<=69. Thus no hyperplane of weight 72 or 75 can contain a weight-38 four-space. This bound is conditional on the saturated four-space; the unrestricted hyperplane bound remains unchanged.
