# The fourth moment gives shorter prime-representation windows throughout almost every square shell

Let M ≤ m ≤ 2M, and put θ₀ = (5√13−15)/8. For each fixed θ₀ < θ ≤ 2/5, every interval I of length at least C M^(2θ) inside (m²,(m+1)²) has the following property outside a single exceptional set of roots of size at most

    M^[2(1 − 18θ²/(25−10θ) − θ) + o(1)].

For each parity separately a positive proportion of the integers n in I have at least c log M representations n=p+F_s+F_t² with different genuine odd primes p in I. All 2k indices in each resulting family of k representations are different. The representations satisfy the original Fibonacci parity rule. For any prescribed η>0 their primes may be required to lie within M^η of n. The exceptional bound counts all integer roots, hence also prime roots. Its exponent is strictly below one precisely when θ>θ₀ within this range. For instance window exponent 379/500 gives exceptional exponent 441078/441875. At window exponent 4/5 the exceptional exponent falls to 162/175.

The former threshold 10/13 in the window length can thus be decreased to any fixed exponent strictly above (5√13−15)/4, approximately 0.75694. This count is uniform over the positions of all windows of one good root. The registered problem asks about every individual unperturbed offset, which is still open.

## Fourth-moment and second-moment estimate

Use Theorem 1.3 and its version after the displayed equation for μ₄ in Gafni–Tao (arXiv:2505.24017). Write U₂=(1−θ)(1−σ)A(σ)+2σ−1 and U₄=(1−θ)(1−σ)A*(σ)+4σ−3. The upper bound takes the lesser of U₂,U₄ for each σ subject to A(σ)≥1/(1−θ)−ε, then a supremum and an infimum over ε. On 3/8≤θ≤2/5 we claim that μ(θ)≤Q(θ)=1−18θ²/(25−10θ).

For σ≤1/2 use the bound 1−θ as in the paper. Up to 19/25 use A≤30/13. From 19/25 to 7/9 use A≤75/34. From 7/9 to 4/5 use A≤81/40. These are upper bounds throughout each interval by direct inspection of the successively decreasing rational rows of Table 1 (including their junctions). With a fixed upper A the resulting U₂ increases because 2−(1−θ)A>0. From 4/5 to 5/6 use A≤3/(2σ). The resulting U₂ is convex in σ, hence use its two endpoint values.

For σ≥5/6 Table 2 gives A*≤12/(4σ−1). Up to σ*=1−3θ/10, which lies in [7/8,279/314), the resulting U₄ is convex and has its maximum at one of 5/6,σ*. At σ* it equals Q(θ) exactly. The A threshold excludes σ>σ*+O(ε) through 279/314 via A≤3/(10σ−7), hence taking ε to zero allows this endpoint. All six successive upper bounds starting at 279/314 through 23/24 have maximum strictly below 8/5, the smallest active threshold. On the remaining tail the authors already exclude the range for the smaller threshold at θ=2/15+Δ in their discussion of Figure 4. Thus no large-σ terms escape the estimate.

Every other endpoint bound is affine in θ. Q is concave on [3/8,2/5] since θ²/(25−10θ) has positive second derivative there. The exact inequalities at both ends therefore imply the full interval; they are checked with integer fractions in fourth-moment-window-exponents.js. This argument needs no assumption on zeta zeros. Solving 2(Q(θ)−θ)<1 yields 16θ²+60θ−25>0, proving the stated threshold.

## Returning to the original square shell

Use the same disjoint intervals argument and matching argument in genuine-prime-matchings-in-square-windows.md, immutable commit 5c55e620389e19bd00960382f6e851730ce8d587. Briefly, with N=M² a sparse interval of length 16N^θ supplies exceptional starting points of total measure at least N^θ. Pick just one such interval per bad shell. This gives N^(Q(θ)−θ+o(1)) bad roots. Inside every other shell the first half of each requested window contains ≫|I|/log M primes. Add separated, parity-fixed Fibonacci offsets with distinct sums and all sizes below M^η. The first moment of the representation graphs is ≫|I| log M and the total pairs of edges sharing a vertex is ≪|I| log M by the translated upper-bound sieve. The matching bound R²/(R+2C) and Cauchy–Schwarz give ≫|I| log M matching edges. The individual matchings have O(log M) edges and live on disjoint ordinary and squared index ranges. Positive proportions of both parities follow. Every prime and target stays in the very same requested interval.

Sources: Ayla Gafni and Terence Tao, *On the number of exceptional intervals to the prime number theorem in short intervals*, Theorem 1.3 and Tables 1–2, https://arxiv.org/abs/2505.24017 . The explicit square-shell and matched Fibonacci conclusions here are derived applications.
