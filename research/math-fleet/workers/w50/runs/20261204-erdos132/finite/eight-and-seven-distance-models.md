# Eight-site route and larger finite cases — 2026-12-05 UTC

## Eight sites

A finite set of eight sites with at most one rare distance has at most four positive lengths by the ordered-pair budget. Its diameter is rare. The new `finite/SaturatedEven.lean` candidate handles the saturated even-cardinality case: if there are four lengths, the diameter occurs once and each of the other three occurs nine times.

The two-length and three-length branches can be excluded without a few-distance classification, using the existing exact anchor work. The six-site obstruction excludes at most two lengths. In a three-length set, pick a generic linear functional taking eight different values and split the sites into its lower four and upper four. If each half contains a diameter pair, the two diameter segments are separated by a line, contradicting the standard fact that disjoint planar diameter pairs cross in their interiors. Thus one half gives four anchors with the two nondiameter lengths. For completeness, diameter endpoints are strict hull vertices by their supporting tangent to the disk centered at the opposite endpoint. Four disjoint diameter endpoints are therefore strictly convex; if their diameter segments were noncrossing sides, the two crossing diagonals would have strictly greater total length by the strict triangle inequality, impossible.

Normalize the two anchor squared lengths to 1 and x. AnchorRatios restricts x to 2, 3, 2+sqrt(3), (3+sqrt(5))/2. For the square and both irrational cases, any three of the four remaining sites already contradict the existing seven-site exclusions. The centered triangle at x=3 has only three extension codes, and a noncollinear anchor triple determines a site uniquely. The rhombus at x=3 has six extension codes with squared diameter 4. The integer chart pairs with numerator at most 48 form precisely two disjoint three-cliques, on indices (0,1,2) and (3,4,5), so four extensions cannot occur. The new EightAnchors.lean formalizes the latter two obstructions as candidates; the geometric extraction of the four anchors, the scaled wrapper, and the final composition still require Lean work.

Independent exact checks (Python, integer arithmetic): 8,208 subsets of the 28 chords of a cyclic eight-vertex set with pairwise compatibility (common endpoint or interior crossing) were enumerated by increasing edge index. The counts at sizes 0 through 8 are 1, 28, 238, 924, 1961, 2440, 1784, 712, 120; there are none with more edges. Every graph has at least four independent four-sets. In fact the elementary split argument avoids this enumeration entirely. The rhombus chart has exactly the two compatible triples above and zero compatible four-sets.

For the four-length branch, the published classification of seven-point three-distance sets (Erdős–Fishburn, Discrete Mathematics 160 (1996), Theorem 1, DOI 10.1016/0012-365X(95)00153-N) is sufficient: deleting either endpoint of the singleton diameter leaves three realized lengths, each of multiplicity at most nine. The centered hexagon has twelve unit pairs and is impossible. Both deletions would be regular heptagons sharing six vertices; three determine a common circle, and one shared vertex then determines the same regular heptagon. This contradicts the distinct deletions. This gives an ordinary classification-dependent eight-site proof; the four-length classification has not been formalized.

## Fifteen and sixteen sites, new classification input

Alon Amit and Claude (Anthropic), *The Largest Planar Seven-Distance Sets*, version 2 dated 4 December 2026, https://hexagonmath.org/pdf/2610.00534v2 (Theorem 1, p. 2, Theorem 16, p. 12) report the complete classifications of at most seven distances for fifteen and sixteen points. The classification is computer-assisted and has not been independently reverified in this worker or formalized in Lean. Conditional on those results, the following additional finite cases of Erdős 132 follow.

Let Q(a,b)=a²+ab+b² in the triangular basis and H={Q=0,1,3}. The paper's two sixteen-site models E1,E2 are H with their three stated added points, and the exceptional fifteen-site model F15 removes two points of H and adds four. The new SevenDistanceModels.lean source encodes these coordinates and exact unordered-pair counts. Independent Python integer counting produced:

| model | Q=1 | 3 | 4 | 7 | 9 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|
| E1 | 33 | 24 | 20 | 24 | 9 | 4 | 6 |
| E2 | 33 | 24 | 18 | 24 | 9 | 6 | 6 |
| F15 | 30 | 21 | 18 | 21 | 6 | 3 | 6 |

For all 32 single-point deletions from E1 and E2 (including similar duplicates), the three lengths with squared values 9,12,13 survive and each has at most 15 pairs. The shortest length has at least 27 pairs. These facts are also encoded in the candidate Lean model lemmas.

Fifteen: failure permits at most seven lengths; Theorem 16 gives the regular 15-gon (all seven chord classes have 15 pairs), one of the single-point deletions, or F15. Each has at least three rare lengths.

Sixteen: failure permits at most eight lengths. If there are at most seven, Theorem 1 forces E1 or E2, both with three rare lengths. If there are eight, the even saturation argument forces a singleton diameter and seven other lengths of multiplicity 17. Deleting either endpoint gives a fifteen-point seven-distance set, all multiplicities at most 17. The nonregular models are impossible since the shortest length has at least 27 pairs (30 for F15). Thus both deletions are regular 15-gons sharing fourteen vertices. They have the same circumcircle and vertex set, an impossibility.

Consequently the first new unresolved cardinality beyond the preceding 11–14 classified cases is 17 (9–10 remain separate). Neither unrestricted root assertion follows. No publication claim. The exact histograms are independently reproducible with the accompanying script; the classification is external, not kernel-proved here.
