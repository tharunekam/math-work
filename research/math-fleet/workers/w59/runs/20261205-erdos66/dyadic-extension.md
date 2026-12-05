# Interval complexity of the mixed rows in a dyadic extension

In extending a set from [0,H) to [0,2H), denote its new membership bits by X_j = 1_A(H+j), 0 ≤ j < H. For each 0 ≤ s < H the exact new representation count is

    r_A(H+s) = r_old(H+s) + 2 Σ_j X_j 1_old(s−j).

Here a negative input has indicator zero. Two new summands add to at least 2H. The unknown part is a linear system with a lower triangular Toeplitz matrix. A common ordering of its columns could make prefix-balanced rounding useful if every row support occupied few intervals. The following bound quantifies a limitation on that approach.

### Finite bound

Take H ≥ 2, M = floor(H/2), B = A∩[0,M), m = |B|. Let R > 0 be an upper bound on r_A(n) for 0 ≤ n < H. For **every** common permutation of the H columns, some row of the Toeplitz matrix has at least

    (M−1)m / (2 H R)

runs of consecutive ones in that ordering.

For any positive step d, the finite set B splits into disjoint maximal progressions of step d. Each progression of length L contributes L ordered representations of the sum of its two endpoints. This sum is less than H, so L ≤ R. Consequently there are at least m/R starts a ∈ B for which a−d is absent from A, with negative predecessors counted as absent.

For two distinct columns indexed u < v < M, put d = v−u. Each start gives a different row s = u+a < H. At this row the entries of the two columns are 1 and 0 respectively. Thus their Hamming distance is at least m/R. In the ordering induced on the first M columns, sum distances for all M−1 adjacent pairs. Some row has at least (M−1)m/(H R) transitions. Restoring the omitted columns cannot decrease its transitions. A binary row with T transitions has at least T/2 runs of ones.

For a hypothetical witness of Erdős 66, R = O(log H). Its count m is of order sqrt(H log H) by the elementary count-square bounds or the sharper Tauberian asymptotic in residue-conditions.md. Thus some row needs at least order sqrt(H/log H) intervals for every common column order. This rules out proving o(log H) uniform rounding error solely by bounding the number of intervals in every row and applying the triangle inequality to unit interval discrepancy. It leaves open cancellation and other rounding procedures.

An independent finite replay checked the bound for every binary subset and induced permutation through H=8 with m>0. The proof above covers every H; it has not been formalized in Lean.

### Stronger rate from the repeated-gap bound

For a witness, the minimum number of starts over all nonzero steps d grows faster than sqrt(H/log H). Otherwise fix K and choose arbitrarily large H and a step with at most K sqrt(H/log H) starts. Intersect the runs with [N,2N] where N=floor((M−1)/2). The count asymptotic shows this window contains at least a fixed positive multiple of sqrt(H log H) elements. The intersections shorter than η log N cover at most Kη sqrt(H log H) elements. Taking η small relative to K and the limiting coefficient leaves a positive proportion in disjoint longer runs of the same step. This contradicts the progression obstruction in repeated-gaps.md. Consequently the common-order one-run lower bound is also little-omega of sqrt(H/log H).
