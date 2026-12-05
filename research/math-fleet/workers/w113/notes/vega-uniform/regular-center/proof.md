# The degree-twelve weighting of the original thirteen-vertex graph

Coordinates below use the original numbering 0 through 12. Write A for the symmetric adjacency matrix and alpha(w) for the greatest weight of an independent set under a nonnegative weighting w of total mass one. The following statements concern this specified graph. They supply exact interior checks for the existing sparse-half problem.

## The least possible independence mass and its sharp stability constant

Put q = (1,3,3,1,3,4,4,3,4,4,3,1,1). Its sum is 35. The original 13 adjacency rows satisfy Aq = 12 times the all-ones vector. Every open neighborhood is independent. Enumeration from the original row masks gives 177 independent sets and 21 inclusion-maximal sets. The weight q gives twelve units to precisely the thirteen open neighborhoods. The remaining eight maximal sets have nine or ten units. Thus alpha(q/35) = 12/35.

For every probability weighting w, alpha(w) is at least each (Aw)_i. Their average with positive coefficients q_i/35 equals 12/35 by symmetry. Equality forces all thirteen coordinates of Aw to equal 12/35. The original integer matrix has determinant -12, so w = q/35. This also supplies a primal and dual certificate for fractional chromatic number 35/12. The optimal dual vertex weights q_i/12 bound each independent set by one. Giving neighborhood N(i) weight q_i/12 covers each vertex exactly once and uses total weight 35/12.

In fact every w satisfies

    alpha(w) >= 12/35 + ||w-q/35||_1 / 208.

Let d = w-q/35 and delta = max_i (Ad)_i. The q-weighted mean of Ad vanishes. When delta is zero, d vanishes by invertibility. For positive delta, the vector h = Ad/delta has q-weighted sum zero and each coordinate is at most one. Put lambda_i = q_i(1-h_i)/35. These nonnegative numbers sum to one and h is their convex combination of the thirteen vectors 1-(35/q_i)e_i. Hence d/delta is a convex combination of v_i = A^{-1}(1-(35/q_i)e_i). The exact matrix 12 A^{-1} is supplied in the certificate and the checker multiplies it by A entry by entry. The largest of the thirteen L1 norms is 208 and occurs at i in {0,3,11,12}. The triangle inequality and alpha(w) >= 12/35 + delta prove the estimate.

For sharpness take v_0 = (-32,9,-26,38,9,-23,12,9,-23,12,9,3,3) and w = q/35 + t v_0, for 0 <= t <= 1/1120. At the right endpoint, the numerator vector on denominator 1120 is (0,105,70,70,105,105,140,105,105,140,105,35,35). Each independent set has endpoint mass at most 385/1120. At the left endpoint it has mass at most 12/35. Affine interpolation bounds its weight throughout by 12/35+t. Every neighborhood other than N(0) attains that value throughout. The distance is exactly 208t, establishing the sharp constant on a nondegenerate segment.

## Exact minimum sparse-half energy at the regular weighting

For unordered original edges use E(s) = sum over {i,j} of s_i s_j. Among all real 0 <= s_i <= q_i/35 of total mass one half, the minimum is

    88 / 4900 = 22 / 1225.

One minimizing half on denominator 70 is (0,5,6,0,0,0,8,0,8,0,6,2,0). Its entries sum to 35 and each lies between 0 and 2q_i. The optimum lies below 1/50 by exactly 1/490.

To justify enumeration for real inputs, fix any two coordinates strictly between their bounds. Keeping their sum fixed gives a closed feasible segment. Along it the energy polynomial has quadratic coefficient -1 for an adjacent pair and zero for a nonadjacent pair. One of its endpoints therefore has no larger energy. Moving there puts at least one more coordinate at a bound. Repeating at most twelve times yields a half with at most one interior coordinate. Since the scaled half has total 35 while all scaled upper capacities 2q_i are even, it must have exactly one interior coordinate. Each endpoint is represented uniquely by its pivot and the mask of other coordinates at their upper bounds. Of the 13 times 4096 candidate choices, 10,722 are feasible. The checker evaluates all 28 original unordered edges for each endpoint using integers. The minimum numerator is 88 and exactly sixteen endpoints attain it. The certificate gives every minimizer and the entire objective histogram.

## The sharp uniform neighborhood for four independent sets

Put U = (1/13,...,1/13). The only independent sets of cardinality five have masks 3139, 3340, 4268, 4739. On the closed probability simplex ball ||w-U||_1 <= 4/39, alpha(w) equals the maximum of the four corresponding masses.

Let g be the mean indicator of the four five-sets. Each vertex occurs in at most two five-sets. For any other independent set S, the entries of 1_S-g are between -1/2 and 1. At U its inner product with U is at most -1/13. If sum(d_i)=0, the positive and negative parts of d both have sum ||d||_1/2. Hence (1_S-g) dot d <= (3/4)||d||_1. For d=w-U of norm at most 4/39, w(S) is at most the mean of the four five-set masses. This proves the formula. Strict inequality holds for each smaller independent set inside the open ball.

The radius is sharp. Let D=2e_4-e_10-e_12. For w=U+tD with t=1/39 all four five-sets and the smaller independent mask 312 have mass 14/39. The derivative of the smaller set's mass is 2 and that of each five-set is -1. Taking t slightly greater than 1/39 leaves w nonnegative and makes the four-set heavier than every five-set. The L1 distance at the tie is 4/39. The checker lists all nine sets attaining the boundary maximum.

## Reproduction

Run `node check_regular_center.mjs C00PrimitiveGuard.lean`. The verifier requires SHA-256 680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b for the original graph source. It reconstructs every independent set, every tested half, and the adjugate by exact integer arithmetic. The matrix and incidence computations, the small-integer energy census, and the finite endpoints supporting the sharpness statements have been checked independently of native theorem assembly. These files record proofs and a computational certificate. A native Lean receipt for these additional results is a separate deliverable.
