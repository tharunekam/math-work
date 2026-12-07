# Protecting the middle diagonal along with the two neighboring ones

The enlarged period is 2446025221773956749641352067531010. The residue r is 1051009078428736115045390774100643. The seventh power of 661711193053009455178086077101207 is r modulo the enlarged period. Reducing r by the old period gives the original residue 165952680463.

The following rows assign a factor of 6^t·r+1. They partition a full period of 36 exponents.

| t | divisor |
|---|---|
| 0 mod 3 | 43 |
| 1 mod 6 | 31 |
| 4 mod 12 | 13 |
| 10 mod 12 | 97 |
| 2 mod 9 | 19 |
| 5 mod 9 | 2467 |
| 8 mod 18 | 46441 |
| 17 mod 36 | 73 |
| 35 mod 36 | 541 |

Lean checks every row for divisibility, order, modulus membership and strict properness. The theorem `finite_plus_three_diagonals` applies `finite_extension` and the enlarged certificate simultaneously. It gives a single seventh power for the three complete diagonals, the full class ℓ≡k+1 (mod 4), and any prescribed finite list of positive coefficients. The root proof remains open.

The independent fourth-power and order-product screening programs concern specific covering methods. Their presence in this repository is not an upstream root proof.
