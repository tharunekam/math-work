# Second-order relative survival multiplier for disjoint parent pairs

Keep the preceding exact-relative bound and first-unequal matching. Conditional on the target child's clock, each pair in group i has joint survival at least the singleton product times (1+delta_i), where delta_i>=0 is a uniform lower bound over the interval. Group i contains M_i>=1 pairs. Conditional Harris association across the disjoint parent pairs and unmatched singletons gives the singleton product times prod_i (1+delta_i)^M_i. The preceding estimator retained only 1+sum_i M_i delta_i.

Nonnegative binomial expansion yields at arbitrary rank and multiplicity:
  prod_i (1+delta_i)^M_i >= 1 + sum_i M_i delta_i
    + sum_i choose(M_i,2) delta_i^2
    + sum_{i<j} M_i M_j delta_i delta_j.
Retain the same division-free fallback when the exact-relative increment is undefined. No division by a survival factor is introduced.

At scale S=10^30, let A_i be the directed integer group correction, so 0<=A_i<=S M_i delta_i. The directed second-order integer correction is
  sum_i floor(A_i^2 (M_i-1)/(2 M_i S))
  + sum_i floor(A_i * sum_{j<i} A_j / S).
Each summand bounds the corresponding scaled binomial term from below. Accumulate the second-order correction before updating the first-order sum. Multiply the singleton integral lower estimate by (S+sum_i A_i+second)/S with downward rounding. The same construction, probabilities, pairings, repairs and fibre counts are used.

One confirmed exact replay: d(20,14) >= 999165554031112861604291497983/10^30 (gain 1434329/10^30); d(19,14) >= 997680192473585146490810069343/10^30 (gain 16010446/10^30).
The 2500 finite rational product checks include 2385 positive directed second-order corrections. Baseline and five-node counts are asserted by the inherited replay. Repair numerator inherited, not re-enumerated. These are constructive lower bounds, not exact limiting densities or a native Lean proof.
