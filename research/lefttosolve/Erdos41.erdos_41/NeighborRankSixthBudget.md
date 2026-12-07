# Explicit full sixth-tail loss at two neighboring B₃ ranks

Take any n≥2²² distinct integer B₃ sites in any prescribed order, and m=⌊15n/16⌋. Write F_k=Σ_(i≤k)e^(2πia_iθ) on the uniform unit circle. At some k∈{m,n},

    k⁻³ ∫_{|F_k|≤4096√k} |F_k|⁶ dθ > 4+2⁻¹⁷,
    k⁻³ ∫_{|F_k|>4096√k} |F_k|⁶ dθ < 2−2⁻¹⁷.

The same statements hold for two such prefixes of any arbitrarily placed consecutive rank block, since B₃ passes to subsets. Both cutoffs and the height-independent onset are explicit. The cap on the remaining mass covers all amplitudes above the displayed threshold, including frequencies escaping more slowly than proportional to k.

## Exact orthogonality

Put Y_k=|F_k|²/k and Y=Y_k when taking one-rank moments. Orthogonality, two-sum uniqueness and three-sum uniqueness give EY=1, EY²=2−1/k, EY³≤6. Since m and n are nested, E|F_m|²|F_n|²=mn+m²−m. The m diagonals in both pairings have been subtracted once. Likewise E|F_n−F_m|⁴=2(n−m)²−(n−m). Therefore

    ||Y_n−Y_m||₂² = 2−2m/n−1/m+1/n > 1/9,
    E|(F_n−F_m)/√n|⁴ ≤ 2/225.

For the first inequality m/n≤15/16 and m≥2²¹ suffice; for the second use n−m≤n/16+1≤n/15.

## Excluding simultaneous small bounded-amplitude moments

Set T=2²⁴ and δ=2⁻¹⁷. Suppose EY³ 1_(Y≤T)≤4+δ at both ranks. Let I=1_(1≤Y≤T). On Y≤T one has (Y−2I)²≤Y(Y−2)²: for 0≤Y≤1 this follows from Y≤(2−Y)², and for Y≥1 it is immediate. On Y>T we bound the squared error Y² using EY³≤6. Expanding the truncated expression gives

    E(Y−2I)² ≤ δ + 4/k + 30/T < 2⁻¹⁶.

Indeed E[Y(Y−2)²;Y≤T] ≤ 4+δ−4(EY²−6/T)+4EY=δ+4/k+24/T. The contribution of the complement is at most 6/T. These estimates also control any atoms at the two cutoffs.

With probability at least 1−1/128 both errors |Y_k−2I_k| are ≤1/16 by the union bound. On such a pair, if the bits differ then one physical amplitude normalized by √n is at least √[(m/n)(2−1/16)] and the other is at most 1/4. Since m/n≥9/10, their difference exceeds one. The triangle inequality for complex amplitudes gives |F_n−F_m|/√n>1. Its fourth moment therefore bounds this event, and

    P(I_n≠I_m) ≤ 1/128 + 2/225 < 1/49.

Taking square roots of the squared error at both ranks and using the triangle inequality yields ||Y_n−Y_m||₂ < 2/7+1/128 < 1/3. This contradicts the exact mixed fourth moment. Subtracting the resulting strict bounded-amplitude lower bound from EY³≤6 proves the tail assertion.

The argument uses B₂ uniqueness for the two-rank mixed fourth moments and a uniform upper sixth moment of 6 at both ranks. It does not assume Brownian path convergence, a cubic diameter, or independence of the consecutive blocks. A single isolated fourth-moment extremal can be modeled by a radial Bernoulli amplitude. The two-rank contradiction comes from the frequency of switches forced by the mixed fourth moment versus the small fourth moment of the increment. `GapPalmEnvelope.md` and `MovingPeakSixthBudget.md` give a separate every-rank bound at the macroscopic amplitude scale under a cubic diameter cap.

## Diameter of the near-extremal ranks

A uniform statement holds throughout each short multiplicative rank interval. Suppose k≤l, q=1−k/l≤1/36, and both truncated moments E[Y_j³;Y_j≤T] are ≤4+δ for j=k,l, with T≥1 and δ≥0. Put E=δ+4/k+30/T. The proof above gives ||Y_j−2I_j||²≤E. Now the exact mixed identity is ||Y_k−Y_l||²=q(2−1/k). A bit switch with neither error exceeding 1/16 costs normalized increment greater than one, since k/l≥35/36. The fourth moment for that increment is at most 2q². The same triangle inequality therefore yields

    √q ≤ 2√(512E+2q²)+2√E ≤ 48√E+3q ≤ 48√E+√q/2.

In particular q≤9216E. For every real M≥1, all ranks in [M,36M/35] whose bounded-amplitude moment is ≤4+δ have diameter at most (36/35)·9216M(δ+4/M+30/T). This follows by taking the smallest and largest such ranks. The proportion of exceptional integers in any such interval is consequently O(δ+1/M+1/T), with an absolute, explicit constant from the diameter bound and the one possible endpoint. The estimate applies to every moving rank origin. Thus any log-rank limit formed by first sending the origin to infinity, then T to infinity, has at most O(δ) mass within δ of the minimal bounded-amplitude moment 4. Equivalently the corresponding maximal escaped-sixth endpoint 2 cannot carry an atom. Near-extremality at adjacent rank scales is what the exact mixed moments rule out.

`NeighborRankSixthArithmetic.lean` checks the integer rounding and four rational comparisons for the explicit two-rank version. The measure and moment argument and its clustering consequence above have paper proofs. The acyclic finite sums for the displayed joint moments are independently rechecked in `verify_neighbor_rank_moments.py`.

