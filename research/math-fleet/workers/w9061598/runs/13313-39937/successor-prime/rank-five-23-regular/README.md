# Fully named profiles with 23 low primes at support 47

Under the simultaneous valuation-six and five-repeat hypotheses, the 169 initial states have 633,773 complete regular profiles with 23 additional simple primes strictly below 2^50−1. The ordered lists are bound by the seed records. Committing every shorter terminal separately gives 10, 124, 695, 2,481, 6,489, 13,923, 28,399, 59,253, and 124,385 terminals at lengths 14 through 22.

For each complete row, let P multiply the seven fixed simple primes and the 23 additional primes, and let v be the sum of the valuations at 2 of their successors. The exact maximum of bitLength(P)+v is 1,162. The attaining row has bitLength(P)=778 and v=384. The enlarged comparison pool contains 685 labels and its product has 28,123 bits. Independent scalar Lucas and quadratic-algebra lifts agreed for both fixed cofactors. Each fixed-pool gcd, each lifted gcd, and the intersection with C are one. The two variable orbits give terminal gcds 15 and 105 and have an outside factor at every required smaller value.

At support 47 these 23 low slots leave exactly the same high-slot budget as 21 at support 45. The high-slot bound adds 989 and yields 2,151, below the required 3,329. This proves the exclusion for these 633,773 complete profiles. Shorter prefixes and residual-dependent large simple primes require their own arguments. The global lower bound here remains 45.

The standalone regular-twenty-three.cjs replays the full ordered forest and each boundary hash. The standalone replay-complete.cjs verifies complete coverage of [0,169), the residues, cofactor separation and bound against complete.json.
