# Capped eleven-site parents from the seven-site classification

Let A have eleven sites, at most five distances, and no distance used by more than thirteen unordered pairs. Then A is a regular eleven-gon. The proof below reduces the only imported small-configuration classification to the published lists on **seven sites with at most four distances**. The computation over those models uses exact rational arithmetic in cyclotomic number fields.

## The convex and diameter cases

The 55 pairs force five distances, since four can account for at most 52 pairs. Write h for the number of extreme vertices of the convex hull. By the Altman–Fishburn equality theorem, if h=11 all eleven sites are a regular eleven-gon. If h=10, the extreme vertices are either a regular decagon or a regular eleven-gon with one vertex removed. They already realize all five distances.

Normalize the polygon to circumradius one. The extra point q lies strictly inside the unit disk, even if it lies in the interior of a hull side. It is not the center, since neither regular polygon has a chord of length one. A circle centered at q meets the circumcircle at at most two points, so each of the five lengths occurs exactly twice among its distances to the ten vertices. In the regular decagon the five squared chord lengths sum to 12; hence the sum of the ten squared distances from q is 24. Their other expression is 10(1+|q|²), impossible for |q|<1. In the punctured eleven-gon the five squared chord lengths sum to 11 and the ten vertex vectors sum to minus the omitted unit vector u. The corresponding equality is 5|q|²+q·u=6, again impossible.

Suppose therefore that h≤9. All diameter endpoints are extreme. Let m be their number. If their diameter graph is not a single cycle on all m vertices, it has an independent set of size at least ceil(m/2). Add the 11−m other points to obtain at least 11−floor(m/2)≥7 points avoiding the diameter. A single cycle has odd length; if m≤7, alternating vertices and all the sites outside the cycle give at least 11−(m+1)/2≥7 points avoiding the diameter. Each of these seven-site subsets uses at most four distances.

## A nine-cycle on all diameter endpoints

In the remaining case, number the nine diameter endpoints counterclockwise from 0 to 8. Distinct diameter edges with no shared endpoint cross. Removing the endpoints of one diameter from the cycle leaves a path whose seven sites alternate across that diameter. The two arcs therefore have four and three sites in their interiors; every diameter joins hull indices differing by ±4.

From each site the four chords of forward steps 1,2,3,4 increase strictly in length. Indeed, each hull side has two endpoints at equal maximal distance from a common opposite site. Its perpendicular bisector meets the convex hull in the segment from the side midpoint to that opposite site. The vertices on the same side of the bisector as the nearer side endpoint are strictly closer to it. Applying this to side (i+k,i+k+1), for k=1,2,3, gives the forward inequalities. Reversing the cyclic orientation gives the backward inequalities. This is the nine-vertex instance of steps 1–2 of Amit–Claude's diameter-cycle argument.

Label the five global distance ranks 0 to 4. Rank 4 is the diameter. Each forward chain on the cycle therefore omits one of the four ranks below 4. For a vertex i write u_i for the omitted rank. The backward chains are increasing exactly when u_i≤u_(i+1)+1 cyclically. The two bounds were also tested independently on all 4⁹ assignments. Among the 262,144 raw assignments, exactly 19,684 satisfy the reverse chains. Every such assignment comes with one of two explicit certificates: two sites whose deletion leaves seven sites avoiding a specified color, or an injective embedding of one of the six colored complete graphs below on five or six sites (together with its injective color map). The edge words are in lexicographic site order.

| Obstruction word | Sites | Raw assignments assigned this witness |
|---|---:|---:|
| Seven-site subset avoiding a specified rank | 7 | 2,701 |
| 001121023401330 | 6 | 5,986 |
| 001121033304404 | 6 | 1,078 |
| 001120231323240 | 6 | 7,852 |
| 001121033304414 | 6 | 741 |
| 0011023342 | 5 | 1,186 |
| 0011012230 | 5 | 140 |

Each of the six excluded words has an explicit cubic identity. A nonzero integer times a product of three squared lengths or differences of distinct squared lengths equals an integer linear combination of mixed 3-by-3 Gram determinants. Every mixed determinant vanishes for differences of vectors in the plane. The product cannot vanish for positive distinct squared lengths. The primitive reflected certificates, the six direct plane-coordinate proofs, and the numerical coverage use no external list of six-site or five-site patterns. The complete 4⁹ numerical verifier writes 64 Lean pages plus their final join. Its separate direct JavaScript run verified all 19,684 witnesses.

## Exact extension of the seven-site anchors

Seven-site sets using three distances are the regular heptagon and the regular hexagon with its center. Lan and Wei classified exactly 42 seven-site sets with four distances (their Theorem 8). Seven sites cannot use two distances. The attached exact test takes all 44 published coordinate models from Git blob `dc3e71e5fc21b7f642ce1b6d9db2b485ee0e78c5` of the affinemess-applets repository and checks their 924 input edge labels against the exact computed values.

Fix a seven-site model S. For a possible extra point y, call an incident squared distance old if it already occurs in S. If three sites have equal distance from y, they are noncollinear and y is their circumcenter. Otherwise every new distance occurs at most twice at y. A four-distance anchor permits at most one new length, so at least five of the seven incident distances are old. Every one of the 42 exact four-distance models has at most three collinear points, as was checked in its coordinate field. Three of the old-distance anchors are noncollinear. Subtracting the three squared-distance equations gives two independent linear equations for both coordinates of y. The same argument applies to the regular heptagon with its budget of two new lengths: there are at least three old-distance sites and no three heptagon vertices are collinear.

For the centered regular hexagon the only remaining case has exactly three collinear old-distance sites, namely −u,0,u for a unit hexagon vertex u. The four other anchors occupy two equal-new-distance pairs. An independent perpendicular bisector of either pair, combined with the difference of the old squared-distance equations, locates y. If both bisectors are parallel to the old-difference equation, rotate coordinates so u=(1,0). The four other vertices are (±1/2,±√3/2). A horizontal pair is forced in each row, so both bisectors give x=0. The squared distances to the center and to u differ by one, are both in {1,3,4}, and therefore are 3 and 4. This leaves only y=±i√3u. All such points were included.

Thus all single extension candidates lie in the coordinate fields of the seven-site models, and they are enumerated by explicit finite lists of linear solves. Arithmetic uses the real power basis 2cos(2π/m) for m=4,8,12,20,28,36, with rational coefficients represented as BigInt numerators and positive common denominators. Distinctness and equality are exact. The search over four additional points rejects a branch as soon as there are six distances or one count exceeds thirteen. Both rejections persist under further extension.

| Total sites | Configurations retained, summed over the 44 fixed anchors |
|---:|---:|
| 7 | 44 |
| 8 | 220 |
| 9 | 207 |
| 10 | 9 |
| 11 | 0 |

The candidate generation tested 35,702 different single extra points after excluding anchor sites, counting separately across the 44 anchors. No nonregular capped eleven-site parent exists. At the saturated twelve-site boundary a one-rare configuration would have six distances with multiplicities 1,13,13,13,13,13. The endpoints of the rare pair would give two capped eleven-site deletions, each regular, sharing ten vertices. Two distinct regular eleven-gons cannot share ten vertices. This proves the saturated twelve-site case from the lower seven-site classification.

The exact computations above were executed in V8. The Lean implementation is under independent stock-kernel grading. The ordinary proof uses the cited convex-polygon, diameter-graph, and seven-site classification theorems; their full canonical Lean coverage is a separate obligation.

[Seven-site catalogue and references](https://github.com/alonamit1729/affinemess-applets/tree/main/tools/fixed-distances) · [Amit and Claude, convex and diameter arguments](https://github.com/alonamit1729/planar-distance-sets/blob/f60293a1805d5574a842e128c09d9d1d884dc78c/seven-distances/paper/seven-distances.tex) · [Exact extension program](https://github.com/tharunekam/math-work/commit/345d9e2405b814650d2bf8943a2674db2b795ea5) · [All 44 per-anchor results](https://github.com/tharunekam/math-work/commit/eb830128dee24e82d4039004bcd87b32738f54b0) · [Finite cover generator](https://github.com/tharunekam/math-work/commit/ccfb7432e48202d6ec9e596e49c5f65bf9eb583a) · [Six direct geometric Lean proofs](https://github.com/tharunekam/math-work/commit/e4924cd5edbf217c8a7e103db86de93f4bd9126c).
