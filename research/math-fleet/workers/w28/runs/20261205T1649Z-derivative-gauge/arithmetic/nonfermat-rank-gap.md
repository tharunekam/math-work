# A quantitative obstruction from the non-Fermat prime factors at three quarters

Let m be squarefree, 2,3∤m. Write D for the product of those primes q|m for which q−1 is not a power of 2, taking D=1 if there are none. Then

    |φ(m)/m−3/4| ≥ c/D³,                 c=2^(−136).                  (1)

The same c works independently of how many Fermat primes divide m or how many additional Fermat primes exist. In particular, whenever |φ(m)/m−3/4|≤h→0, the number t of non-Fermat primes in m satisfies

    t ≥ (1/log 4−o(1)) log log(1/h).                                 (2)

These are statements about all actual ratios in a full window. If 2 or 3 divides m, its ratio is at most 2/3, so such labels disappear at sufficiently small radii. The polynomial bound forces the product of the non-Fermat support to be at least (c/h)^(1/3). The ordinary full derivative at 3/4 is not decided by these necessary conditions.

## Two rational comparisons at one binary digit

A prime of the form 2^v+1 must have v a power of 2: an odd factor of v greater than 1 produces a nontrivial factorization of (2^(v/k))^k+1. Put F_i=2^(2^i)+1. The reciprocal contribution from the Fermat prime divisors of m is therefore

    Z_U=∏_{i∈U}(1+2^(−2^i)),     φ(m)/m=R_D/Z_U,    R_D=φ(D)/D.

We work in the larger class where U may be any subset of the nonnegative integers omitting 6, even if some selected F_i is composite. This enlargement contains all genuine Fermat supports since

    F₆=18,446,744,073,709,551,617=274,177 × 67,280,421,310,721.

The factor q*=274,177 is prime and q*−1=9×30,464. The finite certificate below checks these assertions by division. The elementary identity ∏_{i≥j}(1+2^(−2^i))=(1−2^(−2^j))^(−1) follows from the difference of squares; in particular Z_U≤2.

Write z=4R_D/3=A/B in lowest terms, B≤3D. Two kinds of reference values always differ from z.

* If U is finite, R_D/Z_U has odd denominator, so it cannot equal 3/4.
* If T is a finite set of excluded indices containing 6 and U is its complement, then Z_U=2/∏_{i∈T}(1+2^(−2^i)). Equality R_D/Z_U=3/4 would, on taking odd parts after clearing denominators, give

      (∏_{i∈T} F_i) · odd(φ(D)) = 3D,

  where odd(v) is the largest odd divisor of a positive v. Since q* divides F₆, q*≠3 must divide D. Since q* is prime and D squarefree, q*−1 divides φ(D), forcing 9 to divide the left side. But 3∤D, so this is impossible.

Let N be the least power of 2 at least max(128,log₂(8B)), and write N=2^j. Put P=∏_{i∈U,i<j}(1+2^(−2^i)). Since j≥7, index 6 is still missing when every index ≥j is filled in. The finite head P has denominator dividing 2^(N−1), because the sum of the powers 2^i with i<j is N−1. The cofinite value P/(1−2^(−N)) has denominator dividing 2^N−1: write P=A₀/2^e, e≤N−1, prior to reducing. Both reference values are consequently distinct from z by at least 1/(B2^N).

If j∉U, choose the finite reference P. The difference from Z_U is at most P·2^(−2N)/(1−2^(−2N))≤3·2^(−2N). If j∈U, choose the cofinite reference. Only optional factors at indices >j remain, so the difference from Z_U is at most the cofinite reference times 2^(−2N), hence at most 2·2^(−2N). As 2^N≥8B we get, in either case,

    |z−Z_U| ≥ 1/(2B2^N).

Minimality gives 2^N≤max(2^128,(8B)²)≤2^128 B². Finally |R_D/Z_U−3/4|=(3/4)|z−Z_U|/Z_U, with Z_U≤2 and B≤3D. These bounds give at least [144·2^128 D³]^(−1), proving the weaker displayed constant c. This also proves that the estimate extends to every infinite Fermat subproduct omitting index 6 without needing an irrationality classification.

## Number of non-Fermat primes

Order the t non-Fermat prime factors q₁<⋯<q_t and put D_i=q₁⋯q_i, D₀=1. Keep all the original Fermat factors at each truncation and write R_i for their ratio times φ(D_i)/D_i. Then (1) applies at every i, while

    |R_i−R_t| ≤ ∑_{l>i}1/q_l ≤ (t−i)/q_(i+1)       for i<t.

For h<c/2 and |R_t−3/4|≤h, (1) implies t≥1 and D_t³≥c/h. Let s be the first index with D_s³≥c/(2h). For i<s, c/D_i³≤h+t/q_(i+1) and h<c/(2D_i³), so D_(i+1)≤(2t/c)D_i^4. Iterating gives

    log(c/(2h)) ≤ 3 log D_s ≤ (4^t−1) log(2t/c).

This implies (2): on any sequence with t no larger than a fixed multiple of log log(1/h), the logarithm of the final log(2t/c) factor is lower order; larger t already gives the claim. For every fixed t this proves positive uniform separation, even when the non-Fermat primes have arbitrary sizes. It also implies that the odd part of φ(m) has at least t prime factors counted with multiplicity and is at least 3^t.

## Reproduction

The Node.js verifier checks the F₆ factorization, the primality of 274,177 by exhaustive trial division, its residue modulo 9, and the exact finite and cofinite comparison formulas for all 64 allowable initial heads up to index 6 (index 6 banned), at N=128.

* check-nonfermat-rank-gap.js: 91b46e02fd1948a4dad9c9ce159ee921f333f991
* check-nonfermat-rank-gap.json: 6ad9bf8cc60acaa3fb50e833f9e8b0432f9f3ba2
