# Eleven circular pins at nine distances

If a planar set has at least nineteen sites, uses at most nine positive distances, and eleven of its points belong to a regular N-gon for 11≤N≤19, then it has at least two rare distances. More precisely for N≠12 the only allowable additional point away from the full regular rim is its center; for N=12 the whole board has at most seventeen sites.

## Calibrating the observer

Normalize the circumradius of the regular N-gon to 1. Eleven exceeds N/2. For every step k between 1 and floor(N/2), a chosen eleven-site subset meets its translate by k in the cyclic group, so its old palette is the full s=floor(N/2) chord palette. A noncentral observer has two equal spokes among the eleven circular sites, since the board has at most nine lengths. It lies on a symmetry axis of the full regular polygon through its center and has a nonzero signed radius b on one of the N unoriented axes. At most two vertices lie at any one spoke length. At most 9−s new lengths across the board leave at least 11−2(9−s)≥3 old spokes, including at least two distinct old values.

Write C_j=2cos(jπ/N). With axis a (modulo N, using signed b), the squared distance to vertex j is 1+b²−b C_(a−2j). Two specified old chord squares u and v with coefficients c and d determine b=(u−v)/(d−c). The checker enumerates all choices on the full ring, verifies the first quadratic identity, then computes the entire spoke vector over the real cyclotomic field. All old matches count toward the eleven pins. Among the other spoke classes only the 9−s most frequent can contribute. Requiring that total to reach eleven overcounts the allowed observers independently of which pins were present. Every point on the original full rim is treated separately. The center is tested explicitly.

| N | Distinct calibrated radii counted per axis | Candidates outside the full rim including any center |
| --- | ---: | ---: |
| 11 | 11 | 1 |
| 12 | 96 | 37 |
| 13 | 13 | 1 |
| 14 | 98 | 1 |
| 15 | 105 | 1 |
| 16 | 112 | 1 |
| 17 | 17 | 1 |
| 18 | 270 | 1 |
| 19 | 19 | 0 |

For N=12 either eleven or twelve rim vertices occur; all eleven-subsets are rotations of a one-hole choice. At a fixed hole, the numbers of compatible subsets of the 37 candidates at sizes 11–16 are 1,37,132,168,96,24; if the hole is filled their counterparts have sizes 12–17. No larger subsets survive. The search considers every eligible exterior site in order and checks all new distances, including those between new sites. For every other N all points lie on the circle and possibly its center. A nonradius chord has at most two neighbors per rim site and hence at most n unordered pairs. When the board has 19 or more points these chords yield at least two different rare lengths. Reproduce with `node eleven-regular-rim.mjs`. The field arithmetic is the reusable polygon-real module. This is exact conventional computation, without a Lean transfer from arbitrary real sets.

## The residual form of an eleven-point circle

Let B be eleven distinct sites on a common circle in a nine-distance board. On the unit circle in multiplicative notation, U=B/B has at most 19 elements because each positive chord gives at most two directed ratios besides 1. Kneser's theorem in the abelian circle group gives |U|≥2|BH|−|H| for the subgroup H stabilizing U. This finite subgroup consists of all h-th roots of unity, and h≥3. In particular (2 ceil(11/h)−1)h ≤ 19. Exhausting h=3,…,19 leaves 6 or 11 through 19. In the latter cases B meets only one coset, so it is on a regular N-gon of those orders and was just handled. If h=6 exactly two cosets are used, representing a regular hexagon and at least five vertices of a second concentric rotated regular hexagon. Consequently this two-hexagon sector is the only remaining possibility when a nineteen-site one-rare nine-distance configuration has at least eleven concyclic sites.
