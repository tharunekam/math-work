# All circle-and-center minimizers at order ten and above

Let a finite planar configuration of order `n≥10` lie in a positive-radius circle together with its center. Write `B` for the noncentral sites, `h=|B|`, and `R` for the number of realized distances whose unordered multiplicity is at most `n`. The sharp minimum is the modulo-six expression in OptionalCircleAllOrders.

In the table a deletion can be made at any vertices. All polygons are regular, about the prescribed center at the prescribed radius.

| n modulo 6 | Center absent | Center present (add it to the listed ring sites) |
|---|---|---|
| 0 | No minimizing example | n-gon with one deletion |
| 1 | No minimizing example | Full (n−1)-gon |
| 2 | Full n-gon, or (n+1)-gon with one deletion | Full (n−1)-gon |
| 3 | Full n-gon | No minimizing example |
| 4 | Full n-gon, or (n+1)-gon with one deletion | Full (n−1)-gon, or (n+2)-gon with three deletions |
| 5 | Full n-gon | (n+1)-gon with two deletions |

## Reconstruction

At the minimum `R≤⌊n/2⌋`. OptionalCircleStability.from_budget reconstructs a regular t-gon with the same old spectrum as B, where `n−1≤t≤n+3`. Its hypothesis holds even at the two tight smallest orders n=10,11 by direct integer arithmetic, since `4⌊n/2⌋+6<3(n−1)` for n≥10. These inequalities imply `2h>t`.

Every h-subset of more than half a regular t-gon realizes every angular chord. For any shift e, the subset and its translate intersect in at least 2h−t vertices, and each vertex of this intersection yields a pair separated by e. There are exactly ⌊t/2⌋ old Euclidean lengths and each is rare on the circle. A circumference chord is equal to the radius precisely when 6 divides t: the quotient of the two endpoint unit coordinates then has order six. At that distance the two endpoint orientations are distinct, so for a fixed positive shift the resulting unordered pairs are all distinct. When 6 divides t, t is even, hence 2h−t≥2. Inserting the center adds another h pairs, making that length exceed the ambient rarity threshold h+1. Every other old chord remains rare. If 6 does not divide t, the center contributes one new rare length.

Consequently the number of rare lengths is ⌊t/2⌋ for a ring alone, ⌊t/2⌋+1 for a centered ring with 6 not dividing t, and t/2−1 in the remaining centered case. The possible orders in the table follow by setting this value to the sharp minimum and imposing h≤t. In the centered branch without a radius chord, an odd n gives h=2⌊n/2⌋ and rules out every candidate. For even n the only possible enclosing order is n−1. With a radius chord the order is exactly 2(R+1). The same formulas prove sufficiency for every choice of deleted vertices.

## Exact finite replay

check_circle_minimizers.mjs verifies necessity and sufficiency against 6,690,448 cyclic configurations with circle grid orders up to 22. In 1,153 cases the minimum is attained. The table identifies exactly the same 1,153 cases (1,072 centered, 81 uncentered). Every nonempty cell in the table occurs, including both centered alternatives in residue four. Rotation normalization fixes one radial point at index zero. independent-replay.json records the complete counts. This is an exact finite check of the classification; its unrestricted proof uses the geometric and group statements above.
