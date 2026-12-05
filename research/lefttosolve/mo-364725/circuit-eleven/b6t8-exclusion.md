# The six-binary, eight-ternary circuit case on ten varying labels

There is no rational rank-eleven, twelve-column circuit on ten varying labels with a primitive integral coefficient vector having the remaining profile (b,t)=(6,8), magnitudes five and seven, and no six or unit. This uses the prior rank-eleven physical determinant bound eight and the all-ground order-eight cubic-square classification in TWO-MINIMAL-SUPPORTS.md (c25ac17eb15a75fef4e67f0e8db7b43fd0346904, raw 2b54cd76a234caaaeedbdd5445c0e30f68140be2).

Let T be the eight coefficients nonzero modulo three. The signed coefficients on the other four columns are ±3. Within T exactly one magnitude is five and one is seven, since the binary and ternary supports cover all twelve columns and intersect in precisely two. The remaining six magnitudes are among 2,4,8. Proper subsets of a rational circuit are rationally independent. Select eight physical rows giving a nonsingular square D on T; its determinant is divisible by three from the actual ternary dependence. The order-eight classification gives |det D|=3 and one seven-varying-label shape up to label permutations, removal of common labels, and complementary transpose. The representative in increasing-label bitmask notation has rows 41,49,52,74,82,84,100,104 and columns 116,53,57,86,90,105,106,108. We also include its complementary transpose, with rows equal to the seven-point complements of the old columns and columns the complements of the old rows.

After deleting any common labels of the whole circuit, the other three varying labels are either all present or all absent individually on D. Up to permuting them, adjoin a common set of size c∈{0,1,2,3} to D. This keeps the original row/column orientation of the rectangular problem. Every one of the four other physical chambers is a distinct (4+c)-subset of the ten points outside T. Every such subset is considered. Removing the original common core preserves the physical matrix up to row and column reorientation. Relabeling has the same property; both procedures preserve absolute primitive coefficients and existence of rank-eleven rows.

For an extra chamber x, restrict its ordinary signed simplicial boundary v_x to the eight rows. Fix signs of the four new coefficients to be 3s_i, s_i=±1. Then

    z_T = sum_i s_i q_(x_i),       q_x = −3 D⁻¹ v_x.

In every coordinate, Cramer's rule makes q_x a signed determinant of an order-eight square, so its magnitude is at most three. Reaching seven requires at least three nonzero vectors q_x. Enumerate all four visible chambers, or three visible chambers and one chamber with q_x zero. Signs are taken up to overall reversal by fixing the first visible sign. For each retained magnitude profile the ground width is checked from the union minus the intersection of the twelve chambers. Every row in a true circuit is incident to at least two chambers, so a label common to all chambers cannot vary just through a row. The computation never assumes the incidence of a particular binary square. Every pair of high chambers in the retained data happens to differ by one vertex exchange; this extra filter discards zero full-width candidates.

On every remaining twelve-chamber configuration, form every physical ridge r and retain it when the exact integer sum of its signed incidences times the twelve coefficients vanishes. Any actual row set supporting the relation is a subset of these rows. Their common matrix always has rank eight, hence cannot contain eleven independent rows.

Both the binary and rational rank tests certify the last implication. If eleven rationally independent rows existed then their signed maximal minors would form a nonzero integer multiple of the primitive relation vector. Integrality of the multiplier follows by Bézout from primitivity. The bound eight and coefficient seven force multiplier ±1. In particular at least one maximal minor would be odd, and binary rank would be eleven. The computed binary rank is eight. For a separate rational check, every occupied full-boundary row has at most ten nonzero entries on this ten-point ground, and every square of size ≤11 has determinant magnitude at most 10^(11/2)<1,000,003 by Hadamard. The kernel vector already gives rational rank at most eleven. Ordinary elimination modulo the prime 1,000,003 thus computes the exact rational rank. A separate implementation also reduces all compatible signed rows directly over the integers, eliminating with exact multiplication and row gcds.

For either orientation the row counts are as follows.

| c | visible extra chambers | invisible | signed quadruples examined | admissible magnitudes | full ten-label width | rational rank of compatible rows |
|---:|---:|---:|---:|---:|---:|---|
| 0 | 39 | 163 | 12,575,264 | 2,300 | 378 | 8 in all 378 |
| 1 | 31 | 213 | 7,911,200 | 864 | 0 | — |
| 2 | 23 | 179 | 2,606,912 | 234 | 0 | — |
| 3 | 15 | 97 | 364,000 | 32 | 0 | — |

The native implementation uses signed subset incidence, fraction-free Bareiss cofactors and two independent field rank tests. Source 769fed2c3b75b39ee0273dd1c374cb3d5b8e2437, receipt ab8a40219a7b3b940e3f3b70ce1c997ae303deba. The second implementation uses alternating deletion of sorted vertices, a rational Gauss–Jordan inverse, integer-encoded Cramer vectors and exact integer row ranks. Source 0cca69c1564792ec1219b10cd9de465ddde3349d, receipt 144b43b6bde0c7c7d541a46daebf437b5ec8dea8. The two calculations agree in every entry for both core orientations. This yields the finite six/eight exclusion on its stated hypotheses.
