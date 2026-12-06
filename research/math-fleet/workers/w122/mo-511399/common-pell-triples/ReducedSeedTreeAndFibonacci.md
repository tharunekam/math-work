# Enumerating the reduced Pell seeds and changing the origin

At A=1 the binary descent proves that every square product gives a pair of individually square factors. Write n²=1+x and q²=1+4(h²+1)x, with h,n,q positive. Thus q²=4(h²+1)(n²−1)+1. For fixed h a nonprincipal reduced seed has 1<n<h: the previous bound gives n≤h, and n=h>1 makes 4h⁴−3 strictly between consecutive squares.

## A complete alternating enumeration

For fixed h the centered fundamental interval is reached using the unit with matrix [[2h²+1,h],[4h(h²+1),2h²+1]] on (n,q). Membership in that interval is equivalent to n²≤h²+3/4. For fixed n≥2 the other matrix [[2n²−1,n],[4n(n²−1),2n²−1]] acts on (h,q), and the centered interval is equivalent to h²≤n²−3/4. Thus exactly the larger of h,n can be reduced, strictly below the other, until n=1. Both centered representatives are unique in absolute coordinates for a given signed Pell orbit: neither half-unit boundary is integral, and changing the initial sign of the second coordinate just reverses the indexing after absolute values. The hyperbolic logarithm description in BinarySquareDescent.md gives both directions of the equivalences.

Start at every (h₀,1,1). From a node n<h apply both signed rays of the first matrix, all nonzero exponents in order, until n exceeds H; from each resulting h<n node do the same with the second matrix, until h exceeds H. Along each ray the absolute value strictly grows after the first step, since the starting point is strictly inside the centered interval. Every reduced seed with h≤H occurs by reversing its descent. The case h=0 has only n=1, so positive exceptional seeds come only from h₀≥1.

One need only start h₀³≤2H. The first new n is at least 2h₀²−h₀+1≥h₀². For any h₀<n the smaller of the new |h| on its next two signed unit steps is nq−(2n²−1)h₀. Rationalizing gives numerator n²(4n²−3)−h₀²≥3n⁴ and denominator nq+(2n²−1)h₀<2n²(2h₀+1), since q<2n(h₀+1). Hence the next h is greater than n²/(2h₀), and thus greater than h₀³/2. This proves the finite initial bound.

For H=10^15 the resulting 125,992 starts give 522,776 visited states with maximum depth 71. There are 128,529 nonprincipal reduced pairs at odd h and 1,087 at even h. No pair is duplicated, and all the odd h are different. Thus every odd h≤10^15 has exactly its zero orbit and at most one other. The independent factor-and-square enumeration on every odd h≤6,001 matches all 44 reduced pairs in the overlapping box.

## Which additional seeds give four fixed-height inputs?

Fix odd h≥3 and a reduced seed n>1, q>0. Use the first matrix above to form Pⱼ,Qⱼ starting at (n,q). Set B=4(h²+1), N=2h²+1, Xⱼ=Pⱼ²−1, Wⱼ=N Xⱼ+hPⱼQⱼ. Whenever h² divides Wⱼ, put R=Wⱼ/h² and C=1+B+B R. On positive nondegenerate charts the four marks are h², Xⱼ, Xⱼ₊₁ and R. The original adjacent and fixed-height algebraic identities apply to u=Xⱼ/h, which can be rational; the primitive marks in the assertion are integral. On a regular branch as j→+∞, Wⱼ/Xⱼ→λ=N+h√B and Xⱼ₊₁/Xⱼ→λ², so 1<λ/h²<λ² shows that the growing three marks are distinct and eventually larger than h².

Reduction of the matrix modulo h² gives
```text
Wⱼ ≡ n²−1+(2j+1)hnq mod h².
```
Thus h|n²−1 is necessary, and it is sufficient for a unique j modulo h because then n and q are both units modulo h.

In fact all such nonprincipal seeds are Fibonacci. Put d=2hn−q, a positive odd integer because n<h and 4h²−4n²+3>0. Direct expansion gives
```text
4h²−4dhn−4n²+d²+3=0.
```
As h|n²−1 we have d²≡1 mod 4h. Also h<n² and d=(4h²−4n²+3)/(2hn+q)<2h/n<2√h. Therefore d=1. Equivalently h²−hn−n²=−1 and q=2hn−1. Its positive solutions with n<h are exactly (h,n)=(F₂ᵣ,F₂ᵣ₋₁), r≥2, with F₀=0,F₁=1. To see this directly, the inverse two-step map (h,n)→(h−n,2n−h) preserves the equation and strictly decreases both coordinates until the base (1,1); the inequalities follow from n<h<2n and, for n≥2, 2h≥3n. The forward map (h,n)→(2h+n,h+n) recovers precisely the stated Fibonacci pairs. Conversely n²−1=h(h−n). With q≡−1 mod h, the regular progression becomes j≡−1 mod h. The central j=−1 gives P₋₁=h+n, R=−1 and C=1; it is degenerate. Use the other indices.

For h=3, the j=2 curve (1,40,1226703921) has marks 9,7268415,10481050128,30667597. The j=−4 curve (1,40,8601511361) has marks 9,73491956835,50965320,215037783. This infinite construction allows actual extra inputs to be tested on each chart.

## Affirmative tests

Every odd reduced seed in the 10^15 tree was checked on the original zero-origin pencil for its h at 33 admissible j and 17 signed extra-orbit indices. This gives 4,241,457 models and 72,104,769 moving factor tests. No candidate survived 40 primes. An independent direct signed-matrix calculation verified 3,456 modular comparisons on widely separated tree rows.

On the recentered Fibonacci pencil, the odd h among 2≤r≤500 give 333 parameter pairs, and j=kh−1 for 0<|k|≤64 gives 42,624 models. Residue fingerprints separate every pair of third coefficients for a fixed h. Both the principal seed and the Fibonacci seed were tested through |i|≤512, removing the 392 ordinary neighboring occurrences and the zero height. Of 87,336,184 remaining positions, 2,127 passed the preliminary sieve and none gave an additional positive input. A separate interval scan of 8,512 models with r≤200 and 0<|k|≤32 covers 557,842,432 positions through x≤65,536. All 192 fixed-height controls in range passed, and the remaining survivors supplied no new input. These finite tests do not exclude an exceptional fifth or sixth outside their bounds.
