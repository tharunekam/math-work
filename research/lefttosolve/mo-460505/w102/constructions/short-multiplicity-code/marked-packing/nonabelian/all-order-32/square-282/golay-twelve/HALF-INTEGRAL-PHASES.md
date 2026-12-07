# Half-integral Golay sections and an obstruction to choosing affine lifts

For each of the three internal sections with two medium points, there is an explicit half-integral exterior measure satisfying all 1,093 hyperplane host-count bounds. Each example places total mass one on 23 different projective directions, divided equally between the two affine lifts. Each of these three particular sets of directions is impossible in an integral completion. Its tight hyperplanes force a homogeneous linear system of rank 23 on its 23 signs. This leaves the existence of different integral direction sets open in all three sections.

| Second medium point B | Lower-tight nonzero slice pairs | Rank modulo 5 | Quotient-injective sign choices up to reversal | Fewest violated hyperplanes |
| --- | ---: | ---: | ---: | ---: |
| 41 | 30 | 23 | 2,048 | 67 |
| 136 | 30 | 23 | 2,048 | 69 |
| 459 | 25 | 23 | 4,096 | 66 |

## Coordinates and host counts

Use the Golay section and coordinate convention of [EXTERIOR-SECTIONS.md](EXTERIOR-SECTIONS.md). The internal hyperplane is represented by the six-dimensional ternary vector space. The exterior affine chart has origin at the pivot. The original 12 directions are 1, 3, 9, 27, 81, 243, 363, 398, 440, 427, 313, 133, encoded in base three starting with the first coordinate as units. The first three have weight four and the other nine have weight one. The two internal media are 13 and B, each of weight three. Their section has total weight 27 and exactly one compulsory host, the plane on the first three coordinates.

The companion JSON lists the 23 projective directions for each B. The verification checks that their half-mass on each opposite affine point makes the projected mass at most one per nonzero quotient point. The directions avoid the internal positive points and the forbidden secant directions coming from the fixed pencils. These checks cover the stated relaxation. Incidences among multiple exterior points and the full collection of required planes impose further conditions on a completion.

For a projective normal f, write w for the sum of internal weights on its kernel. Let m be the number of exterior media, z the number of the selected m directions killed by f, and r=m-z. For the zero affine slice, the exterior mass is z and the pivot contributes weight 12. Each nonzero affine slice has half-integral exterior mass r/2. The host counts in the latter two slices both have average w/3-8+r/2. Every host count lies between L and 17, where L is one when f kills the internal host and zero otherwise. The separate internal hyperplane contains one host. Together the 364 normals and three slices give 1,093 hyperplanes. The minimum lower-bound slack in the examples is zero and the minimum upper-bound slacks are 4, 4 and 3.

## Why these three measures cannot be oriented

For a nonzero ternary value let its real sign be +1 at 1 and -1 at 2, with sign zero at zero. Set A[f,i] to the sign of f on the i-th listed projective representative. Any integral choice of lifts has signs e_i in {-1,+1}. Its two nonzero slices have host counts

    w/3 - 8 + (r + (A e)_f)/2,    w/3 - 8 + (r - (A e)_f)/2.

When their average equals the lower bound L, both have to equal L. The corresponding row of A therefore annihilates e. The same conclusion holds at the upper bound. In each example, 23 lower-tight rows alone are independent modulo five. Integer and rational rank are consequently 23 as well. An integral sign vector cannot lie in their kernel. The JSON gives the actual 23 normalized ternary normals for each certificate. The independent exhaustive check chooses opposite quotient signs whenever two directions have the same projective quotient, fixes a global reversal, and counts every remaining orientation. The table gives its minimum violation counts.

## A phase constraint for any number of exterior media

Take any m distinct projective directions in the six-dimensional ternary section. Over all 364 projective normals,

    A^T A = 243 I_m,      sum_f ((A e)_f)^2 = 243m.

Indeed, each nonzero direction has a nonzero evaluation on 486 of the 729 linear functionals. The squared value contributes one and pairing opposite functionals divides this number by two. Two different projective directions are independent. Their pair of evaluations takes each of the nine ordered ternary values exactly 81 times, and the real products sum to zero. The equality follows by expanding the square. For the 23-point examples the required sum is 5,589.

For applications, if the averaged slice count h_f is feasible, each imbalance must obey |(A e)_f| <= 2 min(h_f-L,17-h_f). Thus the local slice margins and the displayed global squared norm constrain every integral lift of a proposed exterior direction set. A saturated slice pair immediately supplies a rational linear equation.

## Reproduction

Run `node check-half-integral-phases.mjs` from a checkout with the companion JSON in the same folder. The verifier recomputes the 1,093 half-integral cuts, all three finite-field ranks, each real Gram matrix and all 8,192 quotient-injective orientations up to global reversal. All calculations use integers. The three examples concern the internal sections at t=2 of the square-282 histogram (9,0,25,3).
