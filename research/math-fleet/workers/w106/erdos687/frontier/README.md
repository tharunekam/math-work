# Weighted certificates for the 31- through 59-primorials

Each entry includes an explicit covering, exact nonnegative integer weights that exclude a covering one site longer, and, when the first weighting fails, a rational certificate explaining why. The seven resulting values of Y are 57, 65, 73, 89, 99, 105 and 117 at prime cutoffs 31, 37, 41, 43, 47, 53 and 59. The numerical endpoints already appear in Hagedorn’s Table 1, with the Jacobsthal convention h = Y + 1. [Thomas R. Hagedorn, *Computation of Jacobsthal’s function h(n) for n ≤ 49*, Table 1](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf#page=2)

| Prime cutoff | Y | Profiles excluded after fixing 2, 3, 5 | Profiles requiring another prime |
| ---: | ---: | ---: | ---: |
| 31 | 57 | 30 | 0 |
| 37 | 65 | 30 | 0 |
| 41 | 73 | 30 | 0 |
| 43 | 89 | 30 | 0 |
| 47 | 99 | 30 | 0 |
| 53 | 105 | 16 | 14 |
| 59 | 117 | 8 | 22 |

## How the certificates work

Fixing the residues for the first three primes gives 30 possibilities. Let S be the sites they leave uncovered and let w(n) be nonnegative weights on S. For each remaining prime p, compute the largest total weight in any one residue class modulo p. If the sum of these maxima is smaller than the total site weight, no choice of one class per remaining prime can cover S.

At cutoff 53 and length 106, exactly 14 of the 30 profiles defeat *every* such choice of nonnegative weights. The file provides rational numbers u(p,r) for those profiles. Each prime's row coefficients sum to at most one and the coefficients hitting any particular site sum to at least one. For any nonnegative weights, multiplying the site inequalities by the weights and summing shows that the row maxima must sum to at least the site weight. This obstruction is exact even when arbitrary real weights are allowed.

Resolve these 14 profiles by fixing the seven possible classes at the next prime, 7. Integer weights then exclude 94 of the 98 resulting profiles. The remaining four each have a rational obstruction and split into 11 residue choices at the next prime, 11. Integer weights exclude all 44 terminal profiles. The 154 terminal profiles (16 + 94 + 44) form a complete disjoint partition of the possibilities. Every coefficient in the rational obstruction checks uses a common integer denominator.

## Reproduction

Run `python3 -I verify.py` from this directory for the independent check. The verifier uses only integer arithmetic and the Python standard library. It checks every explicit covering, the range of every residue, the full coverage of the profile tree, and both types of certificate. The optional `generate.py` uses SciPy to find the certificates. Solver output is only used after the exact inequalities succeed. The 31-primorial also has a separate Lean source and a full-period frequency count in the neighboring directories.

## Exact strength of the fractional test at 53

Fixing the residues at 2, 3 and 5 leaves a set of sites in the interval of length 106. Allow each remaining prime to split a budget of one across its residue classes. Let V be the maximum, over such fractional assignments, of the smallest total coverage of any surviving site. Among the 14 profiles for which nonnegative site weights cannot exclude a cover, six meet the threshold V = 1 exactly. The other eight admit strictly more than unit coverage at every site.

| Optimal fractional coverage V | Number of profiles |
| ---: | ---: |
| 693/703 | 8 |
| 104/105 | 4 |
| 365/366 | 4 |
| 1 | 6 |
| 11215/11178 | 4 |
| 104/103 | 4 |

Every optimum has two witnesses. A fractional row assignment that supplies coverage at least V to every site gives a lower bound. For the upper bound, assign nonnegative site weights summing to one. The least site coverage is at most the weighted mean coverage. For each prime, its contribution to the mean is at most the largest weight in any one class. Our site weights make the sum of these maxima exactly V. This verifies optimality by two rational inequalities.

The reflection n ↦ 107−n exchanges the two parity profiles and takes r to 107−r modulo each prime. The [certificates](optimal53.json) give witnesses for one member of each reflection pair. The [standard-library checker](check_optimum53.py) verifies both members of every pair with integer arithmetic and exact rational division. Run `python3 -I check_optimum53.py` to reproduce the table.

## Minimum depth of a weighted exclusion at 59

At cutoff 59, an explicit residue cover contains 117 consecutive integers. Its two adjacent units modulo the 59-primorial are 706755267010296699193 and 706755267010296699311. To exclude length 118, fix one residue for each of 2, 3 and 5. On any remaining profile, an integer-weight leaf certifies that the sum of the maximum weights of one class per free prime is below the total weight of the surviving sites. An internal node chooses a free prime and includes one child for each residue. The next prime can depend on the previous residue choices.

| Minimum additional depth | Initial profiles |
| ---: | ---: |
| 0 | 8 |
| 1 | 18 |
| 2 | 4 |

The supplied trees give the upper bound in each row. A fractional cover shows that a single weight leaf cannot work. For each of the four depth-two profiles, the data exhibit a fractional cover after at least one residue choice for **every** possible first splitting prime. Whatever that prime, one child therefore requires another split. A fractional cover of such a child also extends to a fractional cover of the parent by giving weight one to the fixed class. These lower bounds prove optimality within this specific branching method.

The four depth-two profiles consist of `(0,0,2)`, `(0,1,1)` and their images under the reflection `n ↦ 119−n`. Prime 7 followed by 13 on the unresolved children suffices for all four. On four other profiles, a single split at 29 suffices even though splitting at 7 leaves a fractional obstruction. The numerical endpoint agrees with Hagedorn’s table. The profile classification concerns how many further residue choices the weighted proof needs.

Run `python3 -I verify59.py` to check the explicit 117-site cover, both reflections, every weight inequality, and each rational obstruction using only integer arithmetic. The SciPy generator can reconstruct the certificate with `python3 generate59.py`. [Certificate](certificates59.json) · [Verifier](verify59.py) · [Generator](generate59.py)

The independent C++20 search works directly with the surviving sites. It finds a cover of length 117 in 371 search nodes and excludes all 30 initial profiles at length 118 in 71,190 nodes. Compile with `c++ -std=c++20 -O2 search59.cpp -o search59` and run `./search59`. [Boolean search](search59.cpp)

The pinned upstream Lean build proves `Erdos687.Y 59 = 117` from this certificate. It checks the explicit covering and all 173 terminal exclusions, then transfers the length characterization to the canonical definition of `Y`. [Formal proof and reproduction](../../checks/erdos687-exact59/README.md) · [Hosted verification](https://github.com/tharunekam/math-work/actions/runs/47512389148)
