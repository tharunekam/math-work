# One intersection between opposite double-maximum planes forces rank seven

In a regular ternary model with weight-twelve pivot and multiplicity histogram (8,3,22,4), suppose exactly one opposite pair of the six double-maximum planes shares a marked ray. The physical span of their quadrangles and three weight-two marks must then have rank seven. The signed kernel roster in commit 72a7eb4cf0963e2ee2074dcabf04021664ed6159 supplies 1,324 potential rank-six cores.

## A pivot in the six-dimensional span

Of the 1,324 cores, four separate cores with one candidate pivot apiece survive the initial ordinary-point restrictions, as listed in nine-internal-pivots.json. Quotienting the span by any of those pivots gives 121 projective directions. There are 81 directions on which a known ordinary point forbids a pivot-plane line. The remaining 40 include every known positive direction. The 37 disjoint quotient lines of the incident pivot planes meet this hyperplane singly, except that each contained line occupies four points. Therefore at most one line is contained. With none contained, three of the 40 directions must be unused; with one contained all 40 are used.

For each resulting set of used directions, the maximum-to-positive and pivot-plane secants constrain which further weight-three points the span can contain. There are 2,025 resulting choices per pivot after including all subsets of possible additional points. If the span contains t weight-three points and a whole pivot lines, it needs t−a additional whole nonpivot planes beyond the six fixed ones. This follows from its hyperplane weight including the weight-twelve pivot, after subtracting its a pivot planes. In each of the 8,100 choices, a direct enumeration of projective four-point caps leaves fewer than t−a candidate whole planes. Each candidate was tested against the original positive and ordinary sets and the chosen quotient directions.

## A pivot outside the six-dimensional span

The hyperplane weight and maximum-star incidence equations force exactly four weight-three marks in the span, and 19 marks there in total. Every exterior point must occur in each of the four maximum stars. Each additional weight-three point outside the six double planes must also meet all 18 exterior points. The formulas and affine coordinate conventions are given in RANK-SIX-THREE-INTERSECTIONS.md.

The complete census gives 1,155,556 candidate cap sections, of which 137,648 satisfy the 364 hyperplane inequalities. The required section partners for the four weight-three points restrict these to 2,196 sections and 2,808 matching problems. Explicit invertible ternary coordinate matrices first group them into 703 and then into 42 cases. The independent map verifier checks each of the 3,511 maps against all 19 rays, the four maxima, every complete double plane, the set of points requiring perfect matchings and every required pair.

The final 42 matchings admit 713,184 initial affine plane options. Searching all 11,798 choices in one compulsory family per case took 1,525,627 nodes and terminated at 886,618 contradictions. No matching survives. The maximum per case was 73,848 nodes against the two-million-node cutoff. The hashes and full per-case counts in nine-split-all-affine-receipt.json therefore certify a complete finite exhaustion.

Run replay-one-intersection-rank-six.sh after rebuilding the nine-dimensional signed-kernel roster at the pinned commit. Its 42 outcomes must agree byte-for-byte with the archived ordered TSV. Rank-seven cases and the disjoint six-double-plane intersection pattern are separate.
