# Every registered rectangle cover would require a prime larger than 2^61

For each prime p>3 let u(p) and v(p) be the multiplicative orders of 2 and 3 modulo p. A single rectangular exponent class satisfying a constant divisibility condition for p has density at most 1/(u(p)v(p)). Uniformly over every choice of prime phases,

```text
sum_{5 ≤ p ≤ 2305843009213693952} 1/(u(p)v(p))
    ≤ 547828272968357895447/737869762948382064640.
```

The two registered rectangular hypotheses for Erdős 203, R1.H1 and R2.H1, also permit algebraic coverage. Allowing every odd-prime grid and one quartic grid still leaves a proportion at least 912/1225 for the rectangles. The difference is at least 369517884537204205821/180778091922353605836800, strictly positive. Hence a complete certificate of either registered rectangular type must use some prime **greater than 2^61**. This theorem applies to arbitrary multipliers and phases with no connection to the worker's existing CRT roster. The affine fibers in the unrestricted root problem are larger than individual rectangles.

If a rectangular class uses step sizes A,B, divisibility at every point implies 2^A=1 and 3^B=1 modulo its assigned prime by comparing neighboring interior points. Thus u divides A and v divides B. Primes 2 and 3 give no positive-density contribution in the interior k,l≥1. For the algebraic bound, one class of residue pairs modulo 4 and one modulo each of 3,5,7 leave the product of 15/16, 8/9, 24/25, 48/49 by the Chinese remainder theorem. Conditional on this set, any additional odd prime q≥11 still takes a fraction at most 1/q². The sum over all such q is at most the sum for j≥5 of 1/((2j)(2j+2)), which telescopes to 1/20. Multiplying the preceding product by 19/20 gives 912/1225. Every finite set of rectangles and algebraic congruences can be counted on a common finite period.

## Orders at small primes

Set X=5,000,000. A sieve and modular exponentiation compute both orders at every one of the 348,511 primes between 5 and X inclusively. Factor p−1 and successively remove each prime factor as long as the respective base raised to the reduced order is 1 modulo p. Summing each 1/(uv) rounded upward to units of 2^-64 gives 4394674112704217089/2^64. The SHA-256 of the ascending records `p u v`, terminated with newlines, is `2318a84fa8a37c8ce6fce022a29448cf318da0d2affcc24c766f5cc57c31e3ef`.

## Bounds for a fixed order

For a=2 or 3, every prime of order n divides the positive cyclotomic integer Φ_n(a). Indeed it divides a^n−1, and cannot divide Φ_d(a) for a proper divisor d of n since that would imply a^d=1 modulo p. The Möbius product formula gives

```text
Φ_n(a) = a^φ(n) · ∏_{d|n} (1−a^(−d))^μ(n/d) ≤ 4 a^φ(n).
```

To bound the correction product above, bound it by the reciprocal of the product of all (1−2^-d), d≥1. The first three factors and the union bound on the rest give a lower bound (1/2)(3/4)(7/8)(1−1/8) = 147/512 > 1/4. The standard product formula and its Möbius inversion are also documented in [Mathlib's cyclotomic polynomial library](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.html).

Write γ=1 for base 2 and γ=65/41 for base 3. Then log₂Φ_n(a)≤γφ(n)+2, as 3^41<2^65. The order at a prime above X is at least 23 for base 2 and 15 for base 3. For n<2^17 the checker computes φ(n) exactly and subtracts a known credit: each already counted prime p≤X of this order consumes at least floor(log₂p) from that cyclotomic logarithm. All the credited primes are distinct.

For each dyadic band L≤n<2L, choose the threshold recorded in the JSON. If the stored exponent is 22, use B=X and the valid lower bound b=89/4 on log₂p for p>X, certified by X^4>2^89. Otherwise take B=2^b for the stored integer b≥23. The number of primes p>B having this order is at most the integer part of (γφ(n)+2−credit)/b. For X<p≤B also use p≡1 mod n. The number of candidate integers is floor((B−1)/n)−floor((X−1)/n). These upper bounds may be added, regardless of any unused cyclotomic budget.

For L≥2^17 the proof uses finite interval estimates. Let W=210 and ρ=∏_{r∈{2,3,5,7}}(1−1/r²). The periodic weight t(n)=∏_{r|gcd(n,W)}(1−1/r) bounds φ(n)/n from above. Its mean on a full period is ρ by CRT. Every partial sum of t(n)−ρ starting at L has absolute value ≤W, by discarding complete periods. Summation by parts against 1/n and the integral bound for the harmonic sum give

```text
∑ φ(n)/n² ≤ ρ(347/500+1/L) + 210/L,
∑ 1/n² ≤ 1/(2L) + 1/L²,
∑ 1/n³ ≤ 3/(8L²) + 1/L³,
```

where each sum runs from L to 2L−1. Here ln 2<347/500 since the first seven nonnegative Taylor terms of exp(347/500) already sum to more than 2. The two power-sum bounds follow by comparing each decreasing function to its integral on [L,2L] plus its first term. For the middle prime range the progression count per n is at most both B/n and (B−X)/n+1. The checker takes the smaller of the two corresponding summed bounds. The log budget for large n discards all small-prime credits, preserving an upper bound.

## High orders and final sum

All bands with n<2^33 now have audited upper bounds for the sum of 1/n² over X<p≤2^61 of order n. The scale-2^64 numerators are 7242938151561437605 for base 2 and 11682857535596163960 for base 3. Each n≥2^33 contributes at most 2^-66 per prime. The count of primes at most Y=2^61 is bounded by (floor(Y/9699690)+1)·1658880+8 using the reduced residues modulo the product of the first eight primes. Finally,

```text
1/(uv) ≤ 5/(8u²) + 2/(5v²),
```

by the square (5/u−4/v)²≥0. Applying this inequality to the primes above X and adding the directly audited contribution below X yields the stated rational upper bound. All dyadic band estimates and the final comparison are replayed using exact integer arithmetic with upward rounding.

## Reproduction

```bash
node rectangle_order_cutoff_61.mjs
```

The checker requires standard Node.js and the neighboring JSON only. It reconstructs the entire small-prime sieve and every dyadic bound. The generic square inequality and final rational subtraction are provided in `RectangleOrderCutoff61.lean`; the cyclotomic estimate, summation-by-parts argument, and full 5M census are mathematical and computational parts of this packet, not a completed Lean proof of the cutoff.
