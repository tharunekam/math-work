# Independent phases at every separated subcubic rank modulus

Let aⱼ be the increasing positive sites of an ordinary B₃ row, Pⱼ=aⱼ/j³. Fix any distinct powers 2≤γ₁<⋯<γ_s<3. In every limiting harmonic distribution over rank intervals with N/M→∞, conditional on the finite price P, the fractional parts
```
{aⱼ/⌊j^γ₁⌋}, …, {aⱼ/⌊j^γ_s⌋}
```
are independent and uniform on the circle. The convergence for continuous observables supported on compact positive prices is uniform over finite or infinite rows and moving windows. Thus each of the changing *integer* moduli has asymptotically uniform relative residues, and separated exponents give independent phases. At γ=3 the quotient is the cubic price itself. The proof also covers moduli arbitrarily close to cubic size, for example ⌊j³/log j⌋ or ⌊j³/log log j⌋.

## Vanishing normalized growth over sublinear adaptive rank lags

Fix 0<c<C<∞. Let kⱼ be any positive integer lags with kⱼ/j→0. On the ranks with c≤Pⱼ≤C, one has
```
(aⱼ₊ₖⱼ−aⱼ)/(kⱼ j²) → 0
```
in moving harmonic probability, uniformly over the B₃ rows (omit any fixed terminal index issue by the large-vertex extension described in *UncappedRankPriceContinuity.md*). The same proof works with the supremum over all 1≤k≤η(j) j for every fixed η(j)→0. This is an uncapped finite-price version of the adaptive rank-window slope collapse.

Here is the deterministic compactness argument. On a shell [K,2K] write F_K(u)=a_{ceil(Ku)}/K³ and clip this nondecreasing function above a fixed constant H>16C+1. Any sequence converging in the monotone graph space to F has its clipped derivative measures converging vaguely on interior rank intervals to the derivative measure of min(F,H), by integration by parts against smooth compact tests. At almost every graph of every stationary limiting shell law this derivative measure is singular: *UncappedRankPriceContinuity.md* gives F'=0 a.e. on the finite part, and clipping makes the remainder constant. Possible jumps, including a transition to infinity, are allowed.

For bounded ranks u∈[1,2] the set of u for which some interval [u,u+δ] with δ≤δ_K→0 carries at least εδ mass under the clipped derivative has Lebesgue measure tending to zero whenever the limit derivative is singular. Indeed, in a slightly larger compact interval enclose a compact subset of a Lebesgue-null support with all but η of the limit mass in a finite union of open intervals of total length <η; choose boundaries avoiding atoms and keep the compact subset in their interior. Outside a slightly larger union the short intervals see only the complement, whose prelimit mass is O(η) by weak convergence (choose the outer compact endpoints at continuity points too). The one-sided weak maximal estimate bounds the exceptional length there by O(η/ε). This estimate follows by a standard disjoint interval selection covering the bad centers by intervals enlarged by a factor three. Send η→0.

A bad discrete rank with aⱼ≤Cj³ gives this high derivative condition throughout its rank cell, using an interval of length (k+1)/K. The physical increment after clipping remains at least a constant times εk/K: the start is below 8C and the required clipped increment tends uniformly to zero. Each rank cell has length 1/K. If a positive weighted fraction of ranks on long windows were bad, a positive proportion of their dyadic shells would have an exceptional fraction bounded below. Conditional empirical laws on these shells are uniformly dominated by a fixed multiple of the overall laws, so each subsequential conditional law is absolutely continuous with respect to the stationary limiting law. But no graph with singular clipped derivative can be approached by a sequence of such bad shells by the preceding deterministic argument. Compactness gives the contradiction. Here one may couple the conditional convergence on the compact metric graph space to pass to almost sure convergence of sampled graphs, or use the closed set of all subsequential limits of bad graphs.

## Rotating one coordinate while freezing the slower ones

For 2<γ<3 and fixed t>0 put kⱼ=⌊t j^(γ−2)⌋, taking kⱼ≥1 past a fixed threshold. The map j↦j+kⱼ is strictly increasing and changes every bounded moving harmonic average by o(1). Endpoint changes are negligible since kⱼ=o(j). In a dyadic shell an increasing shift omits at most O(1+k_{2K}) ranks at its ends and jumps, carrying O((1+k_{2K})/K)=o(1) harmonic weight there; 1/(j+kⱼ)=(1+o(1))/j. These estimates are uniform for all large K and hence suffice for long windows.

On each fixed finite price band, the lag theorem and the first-order denominator expansion give, in harmonic probability,
```
Pⱼ₊ₖⱼ−Pⱼ → 0,
aⱼ₊ₖⱼ/(j+kⱼ)^γ − aⱼ/j^γ → −γt Pⱼ
```
where the second convergence means that the difference from the displayed moving right-hand side tends to zero. Indeed kⱼ/j→0, kⱼ/j^(γ−2)→t, and the numerator increment is o(kⱼj²). At any larger fixed exponent β>γ the same two-site difference is o(1), since its physical scale relative to the γ-coordinate is O(j^(γ−β)). Integer rounding of a denominator introduces at most O_C(j^(3−2γ)) on a bounded price band. When passing to tests supported on finite prices, monotonicity prevents abrupt entries from a much larger price, while the lag estimate excludes large jumps into the band from a bounded smaller one.

Apply this shift to a joint subsequential harmonic law, starting with the smallest exponent >2. Conditional on price and all slower phase coordinates, invariance holds under translation of this coordinate by −γtP for every positive rational t. For every finite P>0 those translations generate a dense subgroup, so the conditional coordinate is Haar. If the smallest exponent is exactly 2, first use the one-step result of *MovingRankModulusEquidistribution.md*: larger exponents freeze under one step and the rotation by −2P is irrational almost surely because the finite price marginal is absolutely continuous. Remove the smallest coordinate after proving it independent of the others and repeat. This proves the joint law.

## More general denominator scales

The same conclusion holds for a finite ordered collection of real positive, eventually C¹ functions Dᵢ(j) with quadratic or larger growth, subject to the following sufficient conditions for each mesoscopic member. Write hᵢ(x)=Dᵢ(x)/x². Require hᵢ(x)→∞, hᵢ(x)=o(x), hᵢ eventually nondecreasing, and xDᵢ'(x)/Dᵢ(x)→γᵢ>0. Order the scales so successive Dᵢ/Dᵢ₊₁→0; the initial exact quadratic member is optional. Use the increasing shift j↦j+⌊t hᵢ(j)⌋. Uniform convergence of the logarithmic derivative gives Dᵢ(j+k)/Dᵢ(j)=1+(γᵢ+o(1))k/j for k=o(j), and the same calculation yields the nontrivial rotation −γᵢtP only at the chosen scale while all larger scales freeze. Rounding to integer moduli again costs o(1). For example the price phase {Pⱼ log j}, equivalently aⱼ divided by j³/log j up to vanishing error, is uniform and independent of all polynomially smaller denominator phases at finite prices.

These arithmetic laws describe necessary finite-price behavior of the original row. They impose no independence assumption on the row and do not yet imply the unrestricted root.
