# Full 21-digit fixed-point search

No 21-digit integer equals the original decimal concatenation of its ascending prime factors and exponents. Together with the preceding complete searches, every nontrivial fixed point has at least **22 decimal digits**.

The nine disjoint first-prime/exponent ranges visited 14,693,103,769 factor-prefix states, tested 176,851,242 integer cofactors in short windows and explicitly visited 43,473,615 large-middle-prime cases. Every integral terminal crossing went through an exact prime/factorization check. There were 0 ordinary integer crossings and 0 large-middle integer crossings, and no prime factorization fixed point. The prior 20-digit result remains independently reproducible.

The JSON contains the exact nine certificates with their Git identifiers. To replay all partitions, run `node decimal_window.mjs --digits 21`. Append the four integer bounds to replay a single partition. [Completeness of the 21-digit extension](exact-21-method.md) · [20-digit predecessor](exact-20.md)
