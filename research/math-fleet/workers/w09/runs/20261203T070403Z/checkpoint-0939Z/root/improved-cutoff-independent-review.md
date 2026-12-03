# Root independent review of the n >= 42,000 refinement

The refinement was independently checked against the original donor comparison,
whose majorization, translation normalization, and mass allocation have also
been reviewed separately. No gap was found. This is a mathematical result for
a restricted dimension range; it is not a complete solution or a Lean verdict.

The widened central interval [.46n,.54n] is compatible with Z+O<=.46n and
Z+O+T>=.55n, including equality at the lower boundary. The H2 deficit
condition 2Z+O>=.502n yields at least .002n^2-2n slack, exceeding n^2/1000
at the cutoff. The zero-count requirement .02n dominates all depleted low
entries in the worst target deletion, and all required layer denominators are
positive in the s<=16n range.

Each of the four count statistics is a sum of a nonincreasing, one-step
1-Lipschitz function. Moving a ball between two boxes changes those two terms
in opposite directions, so replacement sensitivity is at most1, including
moves involving the uncounted distinguished box. This validates the improved
bounded-differences exponent. The closest expectation margin is
4/7.39-14/42000-.502>.038. The binomial Chernoff bound for K0 uses u>=42 and
2e/u <= (11/2)/42 <16/121<=exp(-2), giving exp(-.002n). The noncentral
binomial tail and allocation factors give combined loss at most
45exp(-.038^2 n).

The scalar-binomial ratio factors have loss at most1.01/n; logarithms lose at
most1.02/n. There are at most16n factors, so exp(-17) is a valid uniform lower
bound. Multiplying by the call gap and prefactor yields exp(-17)/(100n^3).
At the cutoff .038^2 n=60.648 exceeds the logarithmic upper bound59, and the
difference increases. The upper-only donor theorem applies because42000>=2501.

Thus every original ordered coefficient is nonnegative for every integer
n>=42000. The remaining finite dimensions are separate obligations. The exact
arithmetic script was rerun; its result is saved alongside this review.

Reviewed source SHA256: 7eddab891d1172fe8f5a29b20c83c2348686c2dc979c8b5e9ca70fb69bc022e9
