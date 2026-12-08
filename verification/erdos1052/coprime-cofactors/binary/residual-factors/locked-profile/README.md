# Small ordinary prime divisors when the binary component supplies 13

Suppose n is unitary perfect, 53 is its unique repeated odd prime, and 13, 127, 211 and 421 divide n. Write $v_2(n)=2m$ with m odd and divisible by 3. Assume $v_2(n)\ge64$ and $v_{53}(n)\ge16$. The level-18 cases with 2657 or 3761 dividing m satisfy these exponent bounds.

In addition to the compulsory primes 3, 5, 7, 13, 127, 211 and 421 and the repeated prime 53, the odd prime divisors of n at most 40,000 must form one of these three sets.

| Possible set | Extra ordinary prime divisors at most 40,000 |
|---|---|
| 1 | 3391, 8191, 13567, 27127 |
| 2 | 3391, 8191, 13567, 16381 |
| 3 | 3391, 6781, 13567 |

Thus 3391 and 13567 divide n in every case. These are necessary profiles. Attainment of any profile and the existence of n remain open.

Run `node verify.js` in this directory. The checker imports the ordinary-tree generator from the adjacent child-sieve directory. It uses exact integer trial division and BigInt arithmetic for all comparisons bounding abundancy.

## Finite catalog

The ordinary abundancy product of 3, 5, 7, 13, 127, 211 and 421 is $6946816/3475355$. Hence any additional ordinary prime is greater than 1783. The factor missing from the core ratio to reach 2 is $1+3894/6946816$.

The binary component supplies 5, 5 supplies 3, 13 supplies 7, and 421 supplies 211. Because m is an odd multiple of 3, $4^3+1=65$ divides the binary component and fixes the incoming supplier of 13. Each ordinary prime other than 3 and 5 is 1 modulo 3. Factor each remaining ordinary successor q+1 as a product of powers of 2 and 53 and distinct smaller ordinary primes. The ordinary descendant trees below the latter primes must be pairwise disjoint by uniqueness of their suppliers.

To generate a conservative catalog through $B=10^{12}$, seed ordinary trees at 13, 127 and 421; their ordinary closures are respectively {13,7}, {127}, and {421,211}. The fixed suppliers preclude 3, 5, 7 and 211 as additional direct children. Retain the possibility of a new supplier of 13 during catalog generation and enforce its actual supplier in the profile search. Induction on q justifies generating new primes q from previously available disjoint ordinary trees. The fixed point uses 8,810 primality tests and contains 987 roots including the three anchors. The numbers of new roots in successive rounds are 47, 212, 335, 229, 100, 46, 13, 2 and 0.

## Bound on the remaining primes in a single solution

Let T sum 1/q over ordinary prime divisors q of this n above B. Whenever q+1 has an ordinary child at most B, assign q to one such child. Assignment is injective because an ordinary prime has one supplier. There are at most 991 available children, counting the 987 roots and 3, 5, 7 and 211, so these q contribute at most 991/B.

For q with ordinary children all above B, assign one child s. Since $q+1\ge2s$, one has $1/q\le [B/(2B-1)]/s$. This assignment is also injective, bounding the contribution by $BT/(2B-1)$.

The remaining q have $q+1=2^a53^b$ with a ≥ 1. For each of the seven b from 0 to 6, the sum of the reciprocals in the dyadic tail is at most $2(B+1)/B^2$. This follows from $1/(v-1)\le(1+1/B)/v$ for v = q+1 and the geometric series starting at the first v > B. For b ≥ 7, summing $2/(2^a53^b)$ gives an upper bound of $3/53^7$. Combining the three cases gives $T<2.1\cdot10^{-9}$. Each logarithmic contribution $\log(1+1/q)$ is at most 1/q. The exceptional prime powers at 2 and 53 contribute a total logarithm below $10^{-18}$ by the exponent bounds in the statement.

## Profile check

Enumerate inclusion or exclusion of each prospective prime at most 40,000 in increasing order. Inclusion requires all ordinary children to be present and their incoming supplier slots to be free. For the larger finite primes, use an upper bound obtained by admitting every compatible descendant possibility independently, even if two such later primes ultimately compete for a supplier. If the sum over this enlarged set, the tail and the two exceptional prime powers still falls short, the selected small-prime profile is impossible.

All logarithms use integer lower and upper bounds in units of $10^{-18}$. For $0\le x\le1$, the bounds are obtained by rounding $x-x^2/2$ down and $x-x^2/2+x^3/3$ up. A prefix whose lower sum already exceeds the upper target is discarded immediately. Of the remaining complete small prefixes, 16 have a finite deficit of at least 1,144,565,261,268 units. The upper bound on T is 2,015,107,643 units. Exactly the three listed profiles survive this check.
