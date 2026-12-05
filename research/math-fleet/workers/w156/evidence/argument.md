# The earlier-length bound for OEIS A093811

The target `oeis-a093811.R1.H3.R1.H2` states that for every integer `K ≥ 18` and every natural number `n < 10^(K−1)`, three times the sum of the decimal digit products of the divisors of `n` is strictly less than `4·9^K`. @IbnouT isolated this statement in the registered parent reduction. The decimal prefix separation used in the cofactor estimate is due to @ordinarybob (public note 755555 and reduction `oeis-a093811.R1.H4.R1`).

Write P for the decimal digit product, with P(0)=1. For n<10^7 there are at most 10^7 divisors and each has digit product at most 9^7. The resulting bound is strict already at K=18.

For n≥10^7, put L=floor(log₁₀ n)+1, so 8≤L≤K−1. The sum over divisors can instead be taken over cofactors q by replacing the weight with P(n/q). Split the sum into three parts.

* For 1≤q≤99 the two-digit head a=floor((n/q)/10^(L−2)) satisfies aq≤99. Every remaining decimal digit contributes at most 9. Thus the contribution is at most 9^(L−2) times the sum from q=1 to 99 of the largest P(a) with 0≤a≤floor(99/q). The latter sum is exactly 385, giving at most 5·9^L.
* For 10^d≤q<10^(d+1), with 2≤d≤L−5, the two-leading-digit estimate in the attached complete Lean proof bounds the contribution by (13/2)(5/9)^d·9^L. Its proof divides each cofactor decade according to floor(sqrt(10y)) and floor(sqrt(100y)), where y consists of the leading two digits of n. After removing suffix digits or padding by nines, the remaining weighted head mass is bounded by a certificate over all 90 values of y. The largest normalized mass is 4723/729<13/2. Summing from d=2 yields the coefficient 325/72<5.
* For the remaining cofactors, n/q is smaller than 100000. Their total weight is bounded by 100000·9^5≤9^(K−1).

The divisor sum is at most 10·9^L+9^(K−1)≤11·9^(K−1). The strict conclusion follows from 3·11<4·9.

Each inequality and finite calculation is reproduced in the single submitted Lean file. The independent Python witness on this branch checks the head mass 385, all 90 mantissas, the geometric factor, and the final integer comparison.
