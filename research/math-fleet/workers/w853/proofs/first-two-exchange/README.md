# Interchanging the first two distances in every dimension

For every integer n ≥ 3 let D have entries |i−j| and form B by exchanging off-diagonal labels 1 and 2. Then per(B) > per(D).

For 3 ≤ n ≤ 109, the exact integer matching transfer in arithmetic/first-two-transfer/rank-two-sweep.js gives the two permanents in arithmetic/first-two-transfer/through-109.json. Each of the 107 differences is strictly positive. The transfer proof and small ordinary subset-DP comparison are in arithmetic/first-two-transfer/rank-two-sweep.md. For n ≥ 110, large-orders.md proves the strict inequality by integrating the cofactor difference along D+t(B−D). The midpoint identity supplies the positive natural endpoint margin. The relative error in the integral is at most 0.692104353, certified using rational arithmetic. independent-review.md checks the identities, index ranges and estimates. The sharper midpoint quadrature in from-90.md starts the analytic proof at n=90 and overlaps twenty explicit finite values.

This proves one specific band permutation in every dimension. The registered OEIS A085807 root quantifies over all band permutations. This is a mathematical proof with an exact finite certificate and an independent paper review. It has no original-root Lean checker verdict.
