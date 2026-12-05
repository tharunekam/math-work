# Exact mixed sums and the obstruction to an additive-complement construction

Let U be the nonnegative integers with base-four digits in {0,1}, and V=2U. Splitting every base-four digit uniquely as a bit plus twice a bit gives U⊕V=ℕ₀. The circle on the plus sign denotes uniqueness. Define

    D={2·4^(j²):j≥0} ⊂ V,     E={4^(j²):j≥0} ⊂ U,
    B=U⊕D,                     C=V⊕E.

For **every** n≥0, the number of ordered pairs (b,c)∈B×C with b+c=n is the number of (d,e)∈D×E with d+e≤n. In fact after specifying d,e, the remaining n−d−e has exactly one U+V representation; conversely b and c uniquely determine their four components. Both shifted-square-exponent sets have counting function asymptotic to √(log n / log 4). Counting pairs with d,e≤n/2 from below and d,e≤n from above proves

    (1_B*1_C)(n) ∼ log(n)/log(4).

B and C are balanced in order of magnitude. On [0,4^m) the original factors have exactly 2^m elements. On arbitrary [0,N] their counts are bounded above and below by fixed positive multiples of √N by monotonicity between consecutive such powers. Uniqueness of U⊕D and V⊕E and the same half-range sandwich show |B∩[0,N]|, |C∩[0,N]| ≍ √(N log N).

Consequently S=2B ∪ (2C+1) has the desired positive logarithmic limit 2/log(4) on every odd target. On even targets its count is r_B(n)+r_C(n−1) at 2n. For u_m=(4^m−1)/3, reflection about u_m/2 pairs every one of the 2^m members of U below 4^m with a member of U. A fixed translate of U occurs inside B. Thus r_B reaches at least 2^m along rows of size Θ(4^m), which rules out this candidate.

## Obstruction for all exact additive complements of ℕ₀

If U,V⊂ℕ₀ satisfy U⊕V=ℕ₀, no candidate S with r_S(n)=O(log(n+2)) can contain affine copies aU+b and a'V+b' with a,a'>0. In particular changing the two slopes, translating the components, or taking many copies cannot complete the mixed-sum construction above. The same argument applies if S contains positive fixed fractions strictly exceeding one half of each finite reflected factor along the radix cutoffs, with fixed affine maps.

For non-singleton factors use de Bruijn's classification: they are formed by grouping the digits of some mixed radix sequence g_i≥2 into two complementary parts. Put N_j=∏_{i≤j}g_i. In [0,N_j) the factors have m_U,m_V elements with m_U m_V=N_j. Each factor is symmetric about half of its maximum digit sum in that block: at positions belonging to the factor, replace digit d by g_i−1−d. The longer factor therefore has at least √N_j ordered self-representations at a single row ≤N_j−1. An affine copy produces the same number of self-representations at a target at most max(a,a')N_j+2max(b,b'). These target indices go to infinity along a subsequence because finite rows have finite counts, and √N_j/log(N_j+2)→∞. If one factor is {0}, the other is ℕ₀ and the conclusion is immediate.

For the positive-fraction version, in a factor with m elements and reflection involution, retaining at least (1/2+η)m elements leaves at least 2ηm whose reflected mate is also retained, by inclusion-exclusion. A fixed η>0 suffices.

Reference for the only classification used: Melvyn B. Nathanson, *Additive systems and a theorem of de Bruijn*, https://arxiv.org/abs/1301.6208 . These results solve a mixed-sum variant and exclude the exact-complement lifting strategy. They leave open a genuinely different pair with both mixed flatness and controlled self-representations.
