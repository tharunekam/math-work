# Isolation of the full curve and an exact quadratic one-point spectrum

Suppose a B₃ seed on the cubic moment curve consists of all parameters in a nonempty union J of multiplicative cosets of index m=o(q^{1/8}). Let S be that parameter set. The [completion-locus theorem](MomentCosetCompletionLoci.md) and the [vertical criterion](VerticalMomentCosetCriterion.md) yield the complete list of individually addable points in F_q³. Every additional point on G is allowed. Off the curve only w_k=(0,0,3k), k≠0, can be added, and exactly when

    [k] and [2k] lie outside J³, and X³−3k does not have all three roots in S.

Thus whether γ(S) itself uniquely determines G is a decision in the multiplicative quotient plus the explicit cubic-root test. In particular J³ equal to the entire quotient suffices. For the general seed S containing even one such coset, G is the unique maximum-cardinality B₃ completion. Every completion B containing an off-curve point has

    |B| ≤ (3071/4096)q + (6q)^{1/3}.

Indeed all its off-curve sites lie on the vertical line, where the scalars form a B₃ set of size v and hence binom(v+2,3)≤q. If B contained more than (3071/4096)q curve sites, the [deletion-resilience theorem](MomentCurveCosetObstruction.md) would preclude every outsider. Conversely a maximal B₃ set lying entirely on the curve must be the whole curve.

For a single quadratic coset, write χ for the quadratic character and s∈{±1} for the sign of the chosen parameters. Then the exact number of **outside-curve** individually addable points, for every sufficiently large q, is as follows.

| Field condition | Number of addable outsiders |
|---|---:|
| χ(2)=−1 | 0 |
| χ(2)=1, q≡1 mod 3, and χ(3)=−1 | (q−1)/3 |
| χ(2)=1 in the remaining cases | (q−1)/2 |

Indeed J³=J in the two-element quotient. The first two vertical tests require χ(k)=χ(2k)=−s, which is impossible in the first case and selects exactly half the nonzero scalars otherwise. If q≡2 mod 3, a nonzero cubic X³−3k cannot have three roots in the field. If q≡1 mod 3, its three roots, when present, have the same quadratic character, since every cube root of unity is a square. Their common sign is χ(3k). The third test can therefore remove parameters only if χ(3)=−1. In that case exactly a third of the eligible half are removed: the square-class and cube-class quotients have coprime orders and are independent in the cyclic multiplicative group. This proves the table for both choices of s. When 2 is a nonsquare, even one half of the cubic moment curve uniquely determines the full curve as its maximal B₃ completion.
