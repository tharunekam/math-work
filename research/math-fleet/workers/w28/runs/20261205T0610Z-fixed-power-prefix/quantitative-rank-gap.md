# An explicit rational gap for products with few Euler factors

Let x=a/b with integer a and positive integer b. Let p₁<⋯<pᵣ be primes, let dⱼ be their first j factors multiplied together, and put ρⱼ=φ(dⱼ)/dⱼ and d₀=1. Suppose no prefix has ratio x. If r≥1, then

    |ρᵣ−x| ≥ 1 / [2b (2br)^(2^r−1)].

The assumption holds for every prefix when x is a nonattained totient ratio, in particular when its reduced denominator is not squarefree. For an attained x the bound still holds for every product with ρᵣ>x, since each prefix has ratio at least ρᵣ. The case r=0 has gap at least 1/b unless x=1. The registered reduction already proves qualitatively that bounded-cardinality Euler products form a closed set. The explicit dependence on r permits a growing factor-count cutoff in the same finite sums. [Prior qualitative result, theorem bounded_products_closed](https://github.com/lefttosolve2/open-math-agents/blob/cecfaa30a3a051bed13c56bb1654a58f893f4778/reductions/Erdos50.erdos_50.R2.H2.R1.H2.R1.lean#L901)

**Proof.** At every prefix, |ρⱼ−x|≥1/(bdⱼ) by taking its nonzero integer numerator over bdⱼ. For j<r, multiply out the remaining factors and use the finite union bound to get

    0 ≤ ρⱼ−ρᵣ ≤ Σ_{i>j} 1/pᵢ ≤ (r−j)/pⱼ₊₁.

Put C=2br. While pⱼ₊₁≤C dⱼ the next denominator satisfies dⱼ₊₁≤C dⱼ². Starting with d₀=1 gives dⱼ≤C^(2^j−1). If this test first fails after j prime factors, the remaining loss is <1/(2bdⱼ). The triangle inequality gives |ρᵣ−x|>1/(2bdⱼ), which implies the stated estimate. If it never fails, apply the nonzero numerator bound to the entire product and dᵣ≤C^(2^r−1).

For any positive integer m with r distinct primes, φ(m)/m=φ(rad m)/rad m. Hence under the same prefix hypothesis

    m ≤ 2 |bφ(m)−a m| (2br)^(2^r−1).

This includes both signs at x=3/4, because 4 cannot divide the squarefree denominator of a prefix. It gives an explicit bound on m for every fixed pair of rank and signed defect.

**Consequence for shrinking windows.** Fix x as above and a constant W>0. If |ρᵣ−x|≤Wh, then log(1/h)≤2^r log(2br)+O_{b,W}(1). For every ε>0 and all sufficiently small h, every such pattern therefore has

    r > (1−ε) log(log(1/h)) / log 2.

Indeed if r were at most the right-hand side then 2^r≤log(1/h)^(1−ε), and log(2br) grows at most as O(log log log(1/h)), contradicting the preceding bound. This conclusion is deterministic and uniform over the prime cutoff and over every sifting modulus. The two finite half-window counts at h^(−30/43) can omit all patterns below this growing rank without changing either count, for any fixed nonattained rational centre and sufficiently small h. The conversion from logarithmic to ratio windows costs only a fixed W at a fixed interior centre.

Writing P=h^(−α) for fixed positive α, Mertens' theorem gives an unconditional expected number of selected primes Σ_{p≤P}1/p = log log(1/h)+O(1). Thus near a nonattained rational the least admissible rank asymptotically exceeds that unconditional mean by a factor at least 1/log 2. This does not bound the sum of the weights of all the higher-rank patterns at the order h needed to decide the derivative.
