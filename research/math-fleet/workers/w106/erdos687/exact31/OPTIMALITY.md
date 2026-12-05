# Minimum integer sample sizes for the 31-primorial certificate

Fix the three forbidden residues modulo 2, 3 and 5. On the remaining sites of the integer interval [1,58], give site n a nonnegative integer weight w(n). For each of the eight primes p from 7 through 31, let C(p) be the largest sum of weights in one residue class modulo p. A certificate has total weight W strictly greater than the sum of these eight capacities.

The exact minima of W are as follows. Columns give the forbidden residue modulo 5.

| Residue mod 2 | Residue mod 3 | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 22 | 22 | 15 | 22 | 16 |
| 0 | 1 | 22 | 15 | 22 | 22 | 16 |
| 0 | 2 | 13 | 16 | 16 | 13 | 15 |
| 1 | 0 | 15 | 13 | 16 | 16 | 13 |
| 1 | 1 | 16 | 22 | 22 | 15 | 22 |
| 1 | 2 | 16 | 22 | 15 | 22 | 22 |

The 30 minima sum to 534. Each entry of the Lean sample gives an explicit certificate attaining its minimum, with difference W − ∑C(p) = 1. The sum of the 30 support sizes is 450. The representatives encode integer weights at most two.

## Exhaustive lower bound

For a proposed minimum M, consider a hypothetical smaller certificate. Its total weight is at most M−1, so its sum of capacities is at most M−2. Every prime's maximum class weight is at least the weight of any one site. The weight of each site is therefore at most floor((M−2)/8). This bound is at most two throughout the table.

The C++ checker traverses the eligible sites in increasing order, assigning each consecutive site every integer weight allowed by this bound and the remaining total budget. It maintains each class mass and the eight capacities using integer arithmetic. Partial assignments gain weight and their capacities can only increase. If their current capacity sum is at least the minimum of the total budget and the largest attainable total after assigning maximum weight to all future sites, no completion is a certificate. The checker prunes precisely on this bound. A partial assignment whose weight already exceeds the capacity sum would be a smaller certificate after all future weights are set to zero. These two tests cover every leaf when the final site has been assigned. The recorded run visited 6,211,134 nodes across the 30 search trees and excluded every certificate below its proposed minimum.

## Reproduction

The standard-library Python verifier reads the certificate directly from the Lean source and compares its weight for each profile to the corresponding row of the exhaustive checker output. The C++17 checker verifies the lower bounds from the 30 claimed sizes alone. It recomputes the sites, residue classes and capacity sums independently of SciPy and of the upper-bound witnesses.

```sh
python3 -I verify_exact31.py
c++ -O3 -std=c++17 -Wall -Wextra -pedantic check_minimum.cpp -o /tmp/check-minimum-exact31
/tmp/check-minimum-exact31
```

The separate minimization script uses SciPy's HiGHS integer solver to discover the upper-bound witnesses. The Python and C++ checks above suffice to verify them and their optimality. The minimality assertion concerns integer site-weight certificates for this fixed choice of the first three primes. Other forms of proof can have different sizes.
