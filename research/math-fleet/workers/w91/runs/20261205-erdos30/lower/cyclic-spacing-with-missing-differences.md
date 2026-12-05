# Spacing in cyclic Sidon sets with missing differences

Let A be a k-element subset of the cycle of length M. Assume all k(k−1) directed differences of distinct marks are distinct. Write e=M−1−k(k−1) for the number of missing nonzero residues and G for the largest clockwise spacing. Then

    k≥63 and 7e≤5k imply 10000 kG > 15001 M.

This conclusion uses only the number of missing residues. It allows their locations to be arbitrary. Independently, the same strict conclusion holds for every such set with M≤k² and M/k≥250000. The latter replaces the threshold of ten million in the original ten-point argument. Cutting inside the largest spacing gives k integer Sidon marks in at most M−⌊15001M/(10000k)⌋ sites.

## A counting bound with omissions

The k spacings are distinct positive integers. Put B=G−k+1. Comparing their sum with that of B,…,G gives kG≥M+k(k−1)/2 and B−1≥⌊(k−1)/2⌋, since M≥k(k−1)+1. For example if k=2a then G≥3a−1, and if k=2a+1 then G≥3a+1. Write h₀=⌊(k−1)/2⌋.

At most ⌊e/2⌋ positive distances in 1,…,h₀ can be missing. Each such residue is strictly below M/2 and comes with a distinct missing negative. This also handles an even M, where the antipodal midpoint lies outside the counted interval. For every 1≤h≤h₀, at least max(0,h−⌊e/2⌋) distances from 1 to h occur. Cut at a spacing larger than h. If s(h) counts the gaps at most h, their runs have at most s(h)(s(h)+1)/2 contiguous subruns. Every represented distance up to h requires some such subrun. The deficit in the sum of the k gaps relative to B,…,G is at least the sum of s(h) for h=1,…,h₀. Hence

    kG ≥ M + k(k−1)/2 + Q(m)
    for 0≤m≤h₀−⌊e/2⌋,

where Q(m) sums the least t with t(t+1)/2≥h over 1≤h≤m. The desired conclusion follows from 10000Q(m)>M+5000(e+1).

## An explicit bound for all finite orders

Assume 63≤k≤250000 and 7e≤5k. Choose m=⌊(k−1)/7⌋ for k≥64 and m=9 for k=63. Indeed h₀−⌊e/2⌋≥k/7−1, and the left-hand side is an integer; at k=63 it is at least 31−22=9. Then 9≤m≤35714 and k≤7(m+1). Since M≤k² and e≤5k/7, it suffices to show

    10000 Q(m) > 49(m+1)² + 25000(m+1) + 5000.

For m=9, Q(m)=26 and the margin is 100. At the triangular number T_t=t(t+1)/2, Q(T_t)=t(t+1)(2t+1)/6. For z=t(t+1), twelve times the margin equals

    z[t(39853−147t)−130588]−360588.

For 4≤t≤267 the bracket is at least 26472 because t(39853−147t)=157060+(t−4)(39265−147t). Since z≥20, the margin is strictly positive. On each interval between consecutive triangular numbers Q is affine and the comparison bound is convex. With T₄=10 and T₂₆₇=35778 this proves the sufficient inequality at every remaining m. The separate unrounded replay at the actual worst e=⌊5k/7⌋ on all 249938 orders finds its smallest margin of 119 at k=70, e=50, M=4881.

## The spectral range

In the ten-point transport estimate, use the smoothing half-width H=1/500000, maximal-gap excess δ=1/10000, cut 7/12, frequency 8π/3, and weights (2,5,7,8,9,9,8,7,5,2). The formulas and density domination use only distinct directed differences and M≤k². Both endpoint bounds on the nonnegative Gram form are strictly negative; the larger is below −1.2129 by exact rational arithmetic. An independent enclosure using whole-integer Fourier magnitude bounds and √3>265/153 gives endpoint bounds less than −0.5947 and −0.1551. Thus H covers every M/k≥250000. When k≥250001 and 7e≤5k, the inequalities k(k−1)+1≤M≤k² give the spectral conditions automatically. This finishes the proof.

[Ten-point transport proof](singer-finite-ten-lag.md) · [Exact finite and spectral replay](verify_defect_spacing.py) · [Replay output](defect-spacing-replay.json) · [Lean arithmetic implications](CyclicSpacingDefect.lean)
