# Whole horizontal residue classes on the period-720 stripe

For one explicit progression of odd multipliers coprime to three, every exponent pair
`(k,720v)` gives a composite `1+m·2^k·3^(720v)` on at least **2809232441278 of 2811586377600 entire horizontal residue classes**. This is **99.9162772895%** of the horizontal axis. The verification treats each guaranteed horizontal class uniformly in every nonnegative vertical parameter v. The other classes count as unresolved in this certificate.

The foundation moves three disjoint prime packets horizontally and uses their stationary factors 271 and 193 alongside 15 ordinary factors. The 4,320-residue check leaves only 555, 1131, 1419, 1995, 2859, 3435, 4011 and 4299. The broad, middle, and last packets check 140², 3² and 36² finite pairs. `Stripe720.lean` encodes precisely this foundation.

Eight pairwise coprime local periods bound the remaining horizontal classes by complete one-dimensional vertical coverage on their finite tori. Five further packets with mixed periods 44, 55, 77, 91 and 143 check additional complete columns. Their combined horizontal counting period is 20,020 before the independent factors 19, 29 and 59. The corresponding condition on the multiplier is compatible with the foundation by CRT. The large fractions concern horizontal exponent columns on the specified stripe, not the whole two-dimensional exponent grid.

Run `python3 stripe_720_mixed.py` to replay the full certificate, including all precursor checks, logarithm and period identities, finite vertical quantifiers, CRT computations, and the final exact residue count. The number of guaranteed columns is a lower bound: a column omitted by the checker need not contain a prime value.

The stripe point `(7755,10800)` remains outside the chosen divisors. Writing `T=2^7755·3^10800`, the exact gcd of `1+T·seed` and `T·modulus` equals one. Dirichlet's theorem on primes in arithmetic progressions therefore gives infinitely many multipliers in this certified progression for which this particular stripe point yields a prime. This verifies a concrete limitation on the universal statement for this multiplier progression while leaving individual multipliers open. The argument uses no primality assumption about the 7,901-digit value at the canonical seed.
