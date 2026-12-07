# Polynomially many levels with very early, almost linearly distant signed translations

In every sufficiently large [N,2N], there are at least N^0.500002 distinct actual levels n having a translation Tᵏ with |k|ₙ=n^(1−o(1)) and original signed distance at most 6.75747 log n. Both signed lifts obey the same bound. This conclusion concerns one or more exceptional far exponents on each exhibited level. At 6.8 log n the population of such moduli is at least N^0.603, at 6.85 it is at least N^0.681, and at 6.9 at least N^0.754. All these levels lie in [N,17N/16]. The individual exponents can simultaneously satisfy k/n→0 and log(k)/log(n)→1. In particular these statements are compatible with the upper bound on the number of reached exponents at most levels.

| Radius coefficient | Guaranteed exponent of the number of distinct moduli |
| --- | --- |
| 6.706 | 0.155 |
| 6.726 | 0.322 |
| 6.75747 | 0.500002 |
| 6.80 | 0.603 |
| 6.85 | 0.681 |
| 6.90 | 0.754 |
| 6.94 | 0.794 |
| 6.99 | 0.827 |

## Six-digit entropy and the two bounds on the norm rate

Fix a probability vector p on digits 1,…,6 from the supplied table. Let D=E(k+1), H=−∑pₖ log pₖ, and Cₖ=[[k,1],[1,0]]. For an iid sequence the logarithm of the first coordinate of C_{k_t}⋯C_{k_1}e₁ divided by t converges in probability to some χ. In detail, the ratio of bottom to top evolves by fₖ(x)=1/(k+x), and the next log increment is log(k+x). Bounded local approximations replace the input state from before the last m digits by zero. Uniformly in the digits the difference in the resulting ratio is O(F_m^−2) by determinant one in absolute value and the Fibonacci lower bound for continuants. For each fixed window the time average converges to its expectation by grouping windows modulo their length into independent subsequences. The upper and lower expectations therefore converge to a common χ. The bottom coordinate has the same rate since it stays within factor 7 of the top coordinate.

Using simply 4 and 5 preceding digits gives explicit certified brackets: the composition of four f-maps is increasing, so substituting zero gives a lower expected increment; the composition of five is decreasing, giving an upper one. The certificate sums the 6⁵ and 6⁶ local laws with rational digit probabilities, integer lower and upper logarithm enclosures, and a geometric bound on the positive atanh remainder. It also computes a lower bound for H. For every input law it verifies strictly

    1/log α + D/χ < stated radius coefficient,     H/(2χ) > stated modulus exponent.

For the 6.75747 row the law is (1510,38954,46690,11668,1122,56)/100000. Here H/D≥0.293307931151375, while χ/D is between 0.2932965086572 and 0.2933061740475. The very small strict margin above a square-root population is checked with exact integer inequalities.

## Prescribing the physical scale

For even t take the typical strings W=C_{k_t}⋯C_{k_1}=R^{k_t}L^{k_{t−1}}⋯L^{k_1}, with marked cost at most (D+o(1))t and first column (x,y) of size exp((χ+o(1))t). Their count is at least exp((H−o(1))t) by the law of large numbers for the negative log probabilities. Different typical matrices have different first columns: all are distinct positive monoid words ending in L, whereas two equal columns would differ by right Rʲ. Also 1≤x/y≤7.

Choose t even just below (log N)/(2χ), with a relative gap tending to zero slowly enough that y=n^(1/2−o(1)) and uniformly y/√N→0 among all retained words. For clarity one can first fix arbitrarily small positive tolerances in all three laws of large numbers, choose t=(1−ε)log N/(2χ)+O(1) with a larger ε, and then pass to a diagonal sequence of tolerances. This gives y²=N^(1−o(1)) with y²=o(N). The strict exponent margins in the table absorb all such errors.

Apply the bounded adjustment from near-earliest-modulus-supply.md. For each W take the largest t₀ with (B^t₀)₂₁ y≤N/16, and choose the bounded integer a to round n=(B^t₀ Tᵃ W)₂₁ into [N,17N/16]. The minor slope change from 13/3 to 7 allows 8≤a≤176, so the same quadratic form gives 0<k=Q(x+a y,y)≍y²<n/2. The explicit conjugate reaches Tᵏ with signed cost at most

    16t₀+2Dt+o(log N)
      ≤ (1/log α+D/χ+o(1))log N,

because 8t₀=(log N−log y)/log α+O(1). There are O(log N) possible (t₀,a). Within a common pair the level is injective on the chosen columns since y< (B^t₀)₂₁ and those row coordinates are coprime. Dividing by this logarithm gives N^(H/(2χ)−o(1)) distinct genuine levels. This is a certificate about infinitely many physical finite groups, without any density-one arithmetic theorem or assumed randomness of their reductions.
