# Repeated greatest primes through cofactor 100 million

For an ascending factorization ending in greatest prime q with exponent e≥3, let F be the preceding cofactor, C its actual encoded prime factorization, and B the decimal place value of e. If q has L digits, the original fixed-point equation is

$$Fq^e=Bq+BC10^L+e.$$

Because the place value of any positive integer u is at most 10u, division by q gives the necessary bound

$$Fq^{e-1}\le (100C+11)e.$$

For the empty prefix use F=1, C=0 and the least possible q=2. Otherwise q exceeds the largest prime factor of F. The ratio of the left-hand lower bound to e increases with e. Consequently the first exponent that fails at the least possible q excludes every larger exponent. A factor 2 or 5 of F must also divide e.

A segmented prime sieve built ascending factorizations for every F through 100 million. For each admissible exponent and decimal width, the test for whether q reaches the crossing compares the increasing function Fq^(e−1) with B+(BC10^L+e)/q, which decreases. Exact integer bisection found no equality.

A second program obtained the factors by repeated smallest-prime division and independently rebuilt C as a digit string. In each width it used the congruence Bq ≡ −(BC10^L+e) mod F. It solved the linear congruence after dividing by gcd(B,F), then evaluated the original equation on every remaining integer in that progression. All 11,869,206 eligible exponent pairs agreed across all 200 cofactor intervals. Only 7,762 integers satisfied the bounds and linear congruence; direct evaluation excluded all of them.

Together with the independent terminal-square result, this excludes every q of multiplicity greater than one for all F≤100,000,000. Any fixed point with such a cofactor must therefore have a greatest prime of exponent one and come from one of the 476 previously isolated arithmetic progressions. No finite upper bound on q or on the overall fixed point is assumed.
