# Directed abundance test for 34-entry boundaries

For each authenticated 34-entry row below 2^50, compare the exact remaining abundance shortfall to the established wide reciprocal upper bound. The repeated bases here are 10321, 13313, 39937, the two factors F and P of F8 and the unknown r. Each of their actual prime powers is at least 2^102. The exponent at 10321 is a positive multiple of 512, the exponents at 13313 and 39937 are at least 64, and the exponent at F is at least eight. The repeated P satisfies P²>2^102. The residual progression product certificate gives r>2^51. The seventh prime power is 2^a, with a≥3328.

Thus the contribution from these seven powers is at most (1+2^-102)^7. The lower bound uses integer rounding down at scale 10^26. The upper bound uses the established disjoint-tip wide forest with its upward rounding and the independently established lower bound 2^56 for a simple root involving r. A strict upper<lower forces another simple prime below the recorded threshold. An already overabundant uncorrected row is impossible. Weak records make no claim.

All rows are reconstructed and checked against their original SHA-256 values by `../rank-six-prefix36-inputs/decode.cjs`. Run `node replay.cjs --complete` to require all 5,720 rows and reproduce every comparison.
