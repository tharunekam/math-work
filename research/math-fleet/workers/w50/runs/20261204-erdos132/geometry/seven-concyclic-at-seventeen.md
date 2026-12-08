# The regular heptadecagon is forced by seven concyclic sites

**Theorem.** Let at least seventeen distinct points in the Euclidean plane determine at most eight positive pairwise distances. If seven of them lie on a circle, there are exactly seventeen sites and they are all vertices of one regular 17-gon. The condition “seven” is sharp: a seventeen-site subset of the triangular lattice in six-circular-sharpness.md has exactly eight distances and six concyclic sites and is not regular.

## From seven pins to one circle and its center

Eight concyclic pins already imply the circle-and-center conclusion by eight-concyclic-at-seventeen.md. Suppose exactly seven sites of A lie on their circle, normalized to the unit circle. At least nine sites of A must then be off the circle and away from its center.

The integer angular classification seven-angular-charts.md covers all seven-pin configurations with at most eight internal chords by either a finite regular host or 46 one-parameter models. For a model with torsion order h and exponents from 0 to L, include all specializations with ord(u〈σ〉)≤2L in the finite list. Combined with all isolated angular sections these give 380 affine orbits of finite regular shapes. Every unit multiplier is explicitly tested up to reflection. The 328 seven/eight-chord and forty six-chord shapes are settled by the split-prime census in seven-angular-charts.md. The remaining twelve are settled in seven-low-regular-hosts.md, including the uncalibrated heptagon and octagon configurations.

For the 46 varying models away from these low orders, complete elimination is performed in cyclotomic polynomial rings. A site off all pin bisectors sees seven distinct spokes. With q old lengths at most 8−q spokes may be fresh, so one can match three distinct old lengths among the first 3+(8−q) pins and solve the distance-difference system for both split coordinates. On a bisector at least four distinct projections occur. Two distinct old matches determine the signed radius. Exact gcds impose the necessary remaining matches. On a parameter factor admitting too many individually compatible sites, compare the rational coordinates and every inter-site squared distance before enumerating compatible subsets. The calculated upper bounds include the seven pins and allow their center.

| Generic internal chords | Models | Residual populations |
|---:|---:|---|
| 8 | 30 | All off-axis eliminants are empty; the largest total upper bound is 9. |
| 7 | 14 | All off-axis eliminants are empty; the largest total upper bound is 11. |
| 6 | 2 | The seven-term progression has upper bound 16 on 235 parameter strata. The two squares with one missing pin have upper bound 16 on 104 joint axial and off-axis strata. |

The exact model outputs are seven-eight-chord-powers.json, seven-eight-chord-cosets.json, seven-seven-chord-models.json, seven-progressive-pins.json and seven-of-two-squares.json. The two six-chord arguments are explained individually in seven-progressive-pins.md and seven-of-two-squares.md. Every possible seven-pin family with exactly seven sites on the circle therefore has too few sites. This proves that all the original sites are on the circle or at its center.

## Identifying the circle configuration without a structural theorem

Let B be the sites on the unit circle and write s=|B|≥16 and U=B/B. A chord determines its oriented quotient up to inversion, so |U|≤17. For any γ=a/b∈U, both B/a and B/b are subsets of U, and their intersection has size at least 2s−17. Equivalently |B∩γB|≥2s−17>s/2. For γ,δ∈U, intersect B∩γB and B∩δ⁻¹B inside B. The common point gives γb′=δ⁻¹c′, so γδ=c′/b′∈U. Inversion also preserves U and 1∈U, hence U is a finite subgroup of the circle. Therefore B is contained in a rotated regular N-gon with N=|U|∈{16,17}. All its chord steps occur, by the definition U=B/B, giving eight positive chords. A radius-length unit chord would require a rotation through ±π/3, of order six, which is impossible for N=16,17. Thus the center would add a ninth distance and cannot occur. It follows that s=|A|≥17 forces N=s=17, as claimed.

Each of the eight distances in a regular 17-gon occurs in exactly seventeen unordered pairs. Consequently an order-seventeen counterexample to Erdős 132 has at most six sites on any circle, and maximum degree at most six in every fixed-distance graph. Every eight-distance planar set of size at least eighteen also has at most six sites on any circle. The statement here is an ordinary, exactly computed theorem. The complete angular enumeration and elimination have yet to be assembled into one kernel-checked Lean result.
