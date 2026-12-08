# Two original inputs have disjoint sets of possible prime witnesses on a near-linear family of prime roots

For an odd prime root m and h=3,11 let P_h(m) be the set of actual odd primes p such that m²+h=p+F_s+F_t² with s,t≥2 and at least one Fibonacci summand odd. There is an effective constant c>0 such that, for every sufficiently large X, at least

    c X^(1−4·10^(−21))

prime roots 23≤m≤X satisfy both of the following:

1. Every member of P₃(m) and every member of P₁₁(m) comes from a nonaxis displacement, even allowing both Fibonacci indices to range without bound.
2. P₃(m) and P₁₁(m) are disjoint.

If the registered conjecture holds, two distinct genuine nonaxis primes are necessary for these original inputs at each of these roots. This theorem establishes disjointness and the axis obstruction without assuming prime existence for either input. Through one million, all 513 simultaneous nonaxis roots do have genuine representations at both inputs and 96 of them have disjoint prime sets; see 739dc686b208b1c2c2e25e0fb97a5b9c09922408.

## Arithmetic certificate and induction

The difference-eight classification 4d4c9c66510f59aa5b8a6b6e8cd8e632626f8645 gives the shared-prime candidates. Besides m²+2−F_s, they comprise the three squared lines with constants −2,−10,3, with the index respectively divisible by 3, divisible by 3 and not divisible by 3; the finite extras have constants −24,−56,−82. Combining the original axis classification adds the squared lines with constants 9 and 1 and the other six fixed polynomial extras.

The reduced class at 0e4116e03977cc2feba9e93933680f3e69530501 has squarefree modulus with 889 prime factors and 3865 decimal digits. All field periods divide L₀=918529560258211546444800000. The replay checks 332053 term congruences, with prime field tests by exhaustive trial division, matrix powers as Fibonacci values, and one independent CRT reconstruction. For the ordinary line only ±3 mod L₀ survive. The squared lines with constants 9 and 1 leave respectively ±4 and ±1,±2 mod L₀/2. For each of the other three squared lines **every eligible index already has a divisor**. The nine fixed polynomial expressions have divisors 6 ↦ 1087, 4 ↦ 5, 2 ↦ 3, -24 ↦ 19, -54 ↦ 23, -2 ↦ 912871, -4 ↦ 3, -56 ↦ 5, -82 ↦ 3 (constant ↦ prime). The certificate states divisibility. Equality to a divisor is addressed in the counting step.

Apply the four-prime doubling proof of 8116582ab1df2bd915bc7875a4c2ac42761fc6ff to this new seed. For current period L=2ʲL₀ take A=112125190461207464165625, u=L/A and primitive primes of F_(5u), F_(47u), F_(3u), F_(7u). The new constraints eliminate the unwanted lifts on the three rows with surviving central indices. The three already fully eliminated rows and the nine polynomial divisibilities persist at every level because the CRT class only narrows. All old periods divide L, whereas every new modulus prime has Q^L=−I and so is fresh. The survivor indices below the positivity cutoff yield m² itself.

For m≤X choose the smallest j with X<F_(L/2−4). Each added prime is <φⁿ for its rank n. Summation gives M_j≤C X^(248/A), as in the four-rank argument. For each of the 889+4j modulus primes, at most O(log X) positive m≤X can give equality to that prime on any of the six lines or nine polynomials. On each line the varying Fibonacci term must be ≤X²+9, so there are O(log X) indices and at most one positive m per index. Delete O(log X log log X) roots to make every relevant divisor proper. Outside this set, the complete original-axis and common-prime classifications give assertions 1 and 2 simultaneously.

Maynard's effective Theorem 3.2 gives every exponent below 1−372/A for this intersection. Since 372/A<4·10^(−21), this proves the numerical exponent. His Theorem 3.3 gives every exponent below 1−248/A with ineffective threshold. The sources and hypotheses for both distribution bounds and the primitive divisors are detailed in the preceding four-rank proof. The infinite result is a written proof with independently executed finite arithmetic.
