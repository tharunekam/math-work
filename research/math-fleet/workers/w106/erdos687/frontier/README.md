# Weighted certificates for the 31- through 53-primorials

Each entry includes an explicit covering, exact nonnegative integer weights that exclude a covering one site longer, and, when the first weighting fails, a rational certificate explaining why. The six resulting values of Y are 57, 65, 73, 89, 99 and 105 at prime cutoffs 31, 37, 41, 43, 47 and 53. The numerical endpoints already appear in Hagedorn’s Table 1, with the Jacobsthal convention h = Y + 1. [Thomas R. Hagedorn, *Computation of Jacobsthal’s function h(n) for n ≤ 49*, Table 1](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf#page=2)

| Prime cutoff | Y | Profiles excluded after fixing 2, 3, 5 | Profiles requiring another prime |
| ---: | ---: | ---: | ---: |
| 31 | 57 | 30 | 0 |
| 37 | 65 | 30 | 0 |
| 41 | 73 | 30 | 0 |
| 43 | 89 | 30 | 0 |
| 47 | 99 | 30 | 0 |
| 53 | 105 | 16 | 14 |

## How the certificates work

Fixing the residues for the first three primes gives 30 possibilities. Let S be the sites they leave uncovered and let w(n) be nonnegative weights on S. For each remaining prime p, compute the largest total weight in any one residue class modulo p. If the sum of these maxima is smaller than the total site weight, no choice of one class per remaining prime can cover S.

At cutoff 53 and length 106, exactly 14 of the 30 profiles defeat *every* such choice of nonnegative weights. The file provides rational numbers u(p,r) for those profiles. Each prime's row coefficients sum to at most one and the coefficients hitting any particular site sum to at least one. For any nonnegative weights, multiplying the site inequalities by the weights and summing shows that the row maxima must sum to at least the site weight. This obstruction is exact even when arbitrary real weights are allowed.

Resolve these 14 profiles by fixing the seven possible classes at the next prime, 7. Integer weights then exclude 94 of the 98 resulting profiles. The remaining four each have a rational obstruction and split into 11 residue choices at the next prime, 11. Integer weights exclude all 44 terminal profiles. The 154 terminal profiles (16 + 94 + 44) form a complete disjoint partition of the possibilities. Every coefficient in the rational obstruction checks uses a common integer denominator.

## Reproduction

Run `python3 -I verify.py` from this directory for the independent check. The verifier uses only integer arithmetic and the Python standard library. It checks every explicit covering, the range of every residue, the full coverage of the profile tree, and both types of certificate. The optional `generate.py` uses SciPy to find the certificates. Solver output is only used after the exact inequalities succeed. The 31-primorial also has a separate Lean source and a full-period frequency count in the neighboring directories.
