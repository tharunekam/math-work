# Independent next-11 supplier ledger (support research)

Pinned W99 input: 4ed1528d37e0966eeeb806e9299b4f26b77f2a4f. This is a disjoint support branch, because the W99 integration run had an active atomic lease and made a fresh commit at 07:49 UTC. No main worker state or control ownership was changed. The 13-and-19 forcing result is a prerequisite, not assumed to have been accepted by the official checker. Credits: @alanaut24's split and seed floor, @PianothShaveck (40581) for residual weights, and the W43/earlier credited finite checkers reused by W99.

## Exact new reduction

Given the registered next-11 balance and 5,7,11,13,19 in P, let S be P minus these five primes. The two stripped products are 161280 and 95095. Dividing the original identity by 630 gives

    2^16 (2^a + 1) prod_{q in S}(q+1) = 2^a * 73359 prod_{q in S} q,

where 73359 = 3^3 * 11 * 13 * 19. In the 17-absent case, 5,7,17,23,137,547 are not in S and do not divide the coefficient. None can divide any successor in S, since then it would divide the right-hand side, contradicting primality and the squarefree support. In particular, the earlier unique supplies 19+1 and 13+1 have spent the 5 and 7 budgets. With the existing residual weights and a%6=1, the remaining 3-valuation is 2, so 27 cannot divide an individual successor.

The seed floor excludes 11,13,19 from the seed; the balance therefore requires each of them in exactly one successor in S (use the existing low_prime_supply result and remove the five fixed successors, none of which contains 11,13,19). The three requirements can share a supplier, but the table records the least possible supplier for each nonempty subset of {11,13,19}, conditional only on the stated forbidden factors and parity. All lower multipliers are listed with exact composite factors or excluded successor divisors.

| Required factors | Product | Minimum locally admissible prime |\n| --- | ---: | ---: |\n| 11 | 11 | 43 |
| 13 | 13 | 103 |
| 11, 13 | 143 | 571 |
| 19 | 19 | 37 |
| 11, 19 | 209 | 3343 |
| 13, 19 | 247 | 1481 |
| 11, 13, 19 | 2717 | 10867 |

The 11-and-19 shared supplier is the important improvement: multipliers 2,4,6,8,12,14 give composite candidates; 10 gives 2089, whose successor contains the forbidden 5. The first admissible multiplier is 16, giving 3343. This sharply reduces the possible contribution to the product ratio of a shared supplier. These bounds are necessary, not sufficient; they do not assert the primes actually occur in any support. The numerical table is independent exact trial division, not a Lean certificate. The Lean file contains the cancellation, exclusion, and generic multiplier proof plus the 3343 case, pending actual elaboration. No claim of parent or leaf proof, official acceptance, or publication. Next integration: import the checked forced pair and seed-floor supply, use the new exclusions and supplier lower bounds in the residual search, and run Lean 4.33.1 on the exact file. No change to the official checker.
