# Finite top groups in dimensions 5 through 228

For dimensions below 40, assume that the top group size satisfies 2 ≤ g ≤ n−2. For dimensions from 40 to 228, allow every 2 ≤ g ≤ 39. In both ranges suppose the singleton size is b = 2n−2−2s with 0 ≤ b < n and the doubled subset satisfies 34(s−1) < 31(n−1).

The direct conditional gap at counts u,v and degree d is D defined in TOP_Q0.md. Its integer scaling g^(d+2)D is independent of n and s. For fixed g let C_U,C_V be the largest coordinates of any point where any such integer is negative, for 2 ≤ d ≤ 3g. All points with u > C_U or v > C_V have nonnegative gaps, in every relevant degree.

A reference rectangle consists of the coordinate intervals [a,A] and [c,C]. An actual hypergeometric product measure can inherit the signed-mass inequality on this rectangle when its two marginal likelihood ratios against the reference marginals are nonnegative and nondecreasing there. The restriction of any upper subset in the actual full grid remains upper on that rectangle. Any omitted point with nonzero actual mass is certified to satisfy u > C_U or v > C_V, so adding its contribution preserves nonnegativity. This argument permits actual upper endpoints strictly beyond the reference support.

The certificate assigns 410,254 triples to 499 reference rectangles. Of these, 214 have nonnegative direct gaps everywhere on the rectangle. The remaining 285 carry positive integer marginal reference weights. Each reference is evaluated in every degree, using the row-cutoff recurrence to test every upper subset, with 7,247 cases in which pointwise positivity alone does not suffice. All arithmetic is exact.

The assignment uses 9,609 integer dimension intervals at fixed k = n−s. Within one such interval, the number of singleton successes b = 2k−2 is fixed. The U marginal is proportional to the product of binomial coefficients choosing u successes among n−k and g−u failures among k. The corresponding V marginal chooses v successes among b and g−v failures among n−b. On an edge with positive left mass, the ratios of successive actual U and V weights are respectively

    (g−i)/(i+1) · (n−k−i)/(k−g+i+1)
    (g−i)/(i+1) · (b−i)/(n−b−g+i+1).

At fixed k, the first ratio increases with n and the second decreases. Thus cross products using the lower endpoint for U and the upper endpoint for V certify both monotone likelihood ratios throughout each dimension interval. If the denominator of the ratio test is nonpositive, the actual left mass at that edge is zero, which already implies the adjacent cross-product inequality. Positive actual masses form contiguous intervals, so initial zeros cause no other difficulty. The certificate checks the attainable bounds separately. This guarantees that an omitted point below a lower reference edge has zero actual mass, and that any reachable point beyond an upper edge lies outside the corresponding negative-coordinate cap.

The complete witness is group-refs-witness.jsonl. The independent verifier check_group_refs.py reconstructs the direct gaps, their cap coordinates and all target triples from the defining inequalities. It checks interval membership without overlap, support containment or sign compensation at every edge, all adjacent reference cross products, and all upper-set masses by scanning the rows in reverse order with prefix minima. Its receipt is group-refs-independent-review.json. The verifier does not import the reference generator.

This calculation replaces the previous 6,961 fixed-k reference boxes and the small-dimension flow comparison, provided that the three-level endpoint statement for n ≤ 39 is used. Its calculation and mathematical implications are separate from a kernel reflection of the witness.
