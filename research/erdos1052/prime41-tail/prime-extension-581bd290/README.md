# Extend the repeated-41 half-exponent prime exclusions to 1913

Under the same registered H2 hypotheses and preceding divisor-class and lower-bound results, let a=v₂(n)=2u, u odd. Every prime divisor of u is 1 or 3 modulo 8 and at least 1523. The preceding lower bound a>=3046 implies u>1. The ten known ordinary primes are K={3,5,7,13,127,163,1303,3301,3361,8191}; any other ordinary prime exceeds 18128. All odd primes other than 41 have exponent one. This uses the same canonical supply argument as the [handoff](../handoff.md), [divisor-class proof](../divisor-classes.md) and [previous exact rows](../exponent_rows.json).

If d divides u and q is an ordinary prime with 4^d ≡ -1 (mod q), then q divides 4^u+1 because u/d is odd. Thus q divides n. Every odd prime child r other than 41 dividing q+1 also divides n, and ordinary supply is unique. A chain ending at an excluded small prime contradicts the support cutoff. If a new vertex supplies 3 or 7, those primes already have known distinct suppliers 5 and 13 respectively; the ordinary square would then divide 2n, another contradiction. The ten new rows below combine these two obstructions.

| d | explicit binary prime q | contradiction |
|---:|---:|---|
| 1523 | 108020109149 | 29 divides q+1 |
| 1553 | 16733127737 | 3 supplied by q and 5 |
| 1667 | 38180969 | 3 supplied by q and 5 |
| 1723 | 136992911173 | 7 supplied by q and 13 |
| 1801 | 23233706849 | 4957 divides q+1 |
| 2003 | 250739578049 | 3 supplied by q and 5 |
| 2113 | 189662881 | q+1 divisible by 94831441, whose successor is divisible by 79 |
| 2131 | 33584561 | 11 divides q+1 |
| 2161 | 14170964957 | 17 divides q+1 |
| 2179 | 409199473997 | 17 divides q+1 |

The first five fill all gaps between 1523 and 1913 left by the preceding rows. The certificate rechecks the relevant earlier rows copied from blob 4c43cc6afe209fe1bd3ce2985cd6f2df812cc7, including the harmless composite index 1537. It exhaustively checks the 25 eligible primes in [1523,1913), with 20 covered by earlier rows and five by the new rows. Trial division proves primality of every vertex, and both modular exponentiation and full integer power divisibility verify each root. All chains and duplicate-supplier products are checked explicitly. The two trial division loops are not independent primality methods.

Therefore every prime divisor of u is at least 1913, and a>=3826. The five other rows give additional separate exclusions. 1913 is not excluded by this certificate. A progression search q=1 mod 4d through 10^9, with further targeted searches through 10^12, found the witnesses. The certificate does not depend on completeness of that search or on the trillion frontier theorem. The [registered upper bound](../handoff.md) remains OPEN; these are necessary conditions, not an upper bound or a stock-accepted Lean proof. No publication is proposed.

Replay: python verify.py > stdout.txt. Exit 0; exact hashes in receipt.json. Credit sess-20261208-1548-a6cb for prior rows and divisor-class argument.
