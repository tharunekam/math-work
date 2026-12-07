# The minimum heavy codewords and the largest dense hyperplanes

Under the six-full hypotheses of [DENSE-SECTION-BOUNDS.md](DENSE-SECTION-BOUNDS.md), every weight-five word of the [21,7] heavy evaluation code vanishes at the pivot when its functional is evaluated in the ambient seven-space. If its kernel has 16 heavies, the following are the only remaining section counts.

| Maxima in the hyperplane | Lights in the hyperplane | Pivot in the hyperplane | Internal nonpivot hosts | Internal pivot hosts |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 1 | 12 | 0 |
| 0 | 3 | 1 | 12 | 1 |
| 0 | 6 | 1 | 12 | 2 |
| 1 | 2 | 1 | 14 | 0 |

In the last row the interior maximum's two omitted neighbours are precisely the two interior lights. These are necessary profiles; existence of a section with any of them remains open.

## The five exterior heavies

Write H for the hyperplane. The five exterior heavies form the minimum-support configuration from the preceding note. Every one of their ten pairs is on a distinct heavy-only host, and no other heavy-only host meets the exterior set. Thus twelve of the 22 heavy-only hosts are contained in H. Each exterior heavy has exactly four heavy-only hosts, so is on no two-maximum host. It meets each maximum on its own one-maximum host.

Let a count the interior maxima, m=5-a the exterior maxima, l the interior lights, and e the indicator of the pivot being inside. Since H contains at most 17 dense points, a is zero or one. Every exterior maximum has eight one-maximum hosts. Each such host must contain another exterior point, as three interior marks of a quadrangle would imply the whole host is internal. The five exterior heavies supply exactly 5m incidences on these 8m hosts. Each exterior light supplies at most three. Therefore 13-l is at least m.

If p and q are the numbers of internal nonpivot and pivot hosts, the exact weight formula gives

    p+q = 8+(4a+l)/3+4e.

For a=0, every nonpivot host apart from the 22 heavy-only ones carries a maximum. Hence p=12. The bound l<=8 forces e=1 and then q=l/3. This leaves the first three rows.

For a=1, let k count the internal hosts through the unique interior maximum. It meets all 16 interior heavies and at least l-2 interior lights, because it has just two omissions in total. Each of its twelve nonpivot hosts meets at most one further interior point unless the whole host lies in H. An internal host contributes three more interior marks at that maximum. Hence 12+2k is at least 16+l-2, and k is at least the ceiling of (l+2)/2. We have p>=12+k, l<=9 and 4+l is a multiple of three. Substituting l=2,5,8 in the exact weight formula leaves only e=1,l=2,p=14,q=0,k=2. The maximum then has capacity for exactly sixteen interior neighbours, all heavy, so its two omissions are those two lights.

## At most four hyperplanes contain 17 dense marks

The complements on D of these hyperplanes are distinct nine-subsets of a 26-set. Two distinct hyperplanes meet in a rank-five flat with at most ten dense points, so their complements intersect in at most two. For defect at most two the rank-five bound is nine, and their complements meet in at most one. Four nine-sets on 26 points have total pairwise intersection at least 36-26=10, exceeding the six available pairwise intersections in the small-defect case. Thus at most three such hyperplanes exist at small defect.

In the remaining two cases the whole ambient space contains respectively 39 or 40 four-dense nonpivot hosts, from the exact host-type count. Five of the nine-sets would have total pairwise intersection at least 45-26=19, compared with maximum 20. At least nine of the ten pairs therefore have intersection two. The corresponding hyperplane intersections contain ten points of D, so by the rank-five bound through a four-dense host they contain no such host. If the last pair also has intersection two it cannot share one either. Otherwise its complements meet in one, its common rank-five flat contains nine dense points, and any four-dense host there must have a double fibre: projection of the other five points has only four projective quotient directions. There are at most three such host centers globally. Thus at most three duplications occur among the five lists of four-dense hosts. Each of the five lists contains at least nine, so the ambient space would contain at least 45-3=42 four-dense hosts. This contradicts its 39 or 40.

In particular the number of nonzero words of weight nine in the full [26,7] evaluation code is at most eight, or six at small defect. Each hyperplane functional has two nonzero scalar multiples. The companion integer script verifies the displayed finite section profile arithmetic.
