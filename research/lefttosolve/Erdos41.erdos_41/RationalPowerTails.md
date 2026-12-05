# Eventual B₃ for integer parts of all rational exponential sequences

For every rational λ>1 other than 2, the sequence of integer parts floor(λⁿ) has a tail whose value set is B₃. Its **least** valid starting exponent is effectively computable. Base 2 has no B₃ tail because 2ⁿ+2ⁿ+2^(n+2)=3·2^(n+1) for every n. This classifies the literal floor operation for all rational bases; it does not choose arbitrary tags or substitute a different sparse sequence.

Write λ=p/q in lowest terms. For p≥4, any signed combination with at most three positive and three negative terms, after equal exponents on opposing sides are canceled, has no nonempty zero subsum. If a subsum vanished, divide by its lowest power λ^j, multiply by a sufficient power of q, and reduce modulo p. Since q is invertible modulo p, the coefficient of the lowest exponent must be divisible by p. It is a nonzero integer of absolute value at most three, a contradiction. This only uses coprimality, so p need not be prime.

For each candidate the recursion in ThreeHalvesPowerTail.md applies with p and q in place of 3 and 2. It computes an explicit positive δ such that each admitted real signed sum is at least δ λ^N in absolute value, where N is the largest remaining exponent. At each node n/p^d, the tail is dominated once 2·left·q^j≤|n|p^(j−d). This occurs after finitely many gaps j because q<p. All tests are integer comparisons. If N is beyond the first cutoff with δ λ^N>3, equality of two integer triple sums is impossible even after floor errors.

Below that cutoff all powers and floors can be computed by exact integer division, so the least tail is a finite problem. Add distinct floor values in descending exponent order, maintaining all unordered triple sums, and stop at the first collision. If an earlier floor repeats an existing value, adding it does not change the value set. Equality using fewer residual terms on either side is also detected by padding with a common value. More explicitly, when testing a finite cutoff row with at least one value, pad by that value. Any hypothetical collision with all canceled high terms and at least one residual term already uses such a value. If the finite row is empty, no residual terms below cutoff exist.

The remaining rational cases are λ=3,3/2,2. The integer powers of 3 themselves form a B₃ set: in an unbalanced-at-the-lowest-exponent equality of two triples, the full three copies of the least power would lie on one side, and the three larger terms on the other could not have that sum. The least starting exponent is zero. The exact answer for 3/2 is eleven, with its one possible unbalanced proper zero block treated separately in ThreeHalvesPowerTail.md. Base 2 was excluded above.

| Rational base | Least starting exponent | Certified upper cutoff for any nondegenerate collision |
| --- | ---: | ---: |
| 4/3 | 28 | 54 |
| 5/2 | 1 | 9 |
| 5/3 | 10 | 26 |
| 5/4 | 36 | 85 |
| 7/3 | 2 | 13 |
| 7/4 | 5 | 21 |
| 7/5 | 21 | 42 |
| 7/6 | 73 | 147 |
| 8/3 | 2 | 8 |
| 8/5 | 7 | 30 |
| 8/7 | 90 | 166 |
| 9/5 | 10 | 25 |

The cutoff column is the first exponent at which the analytic bound precludes a collision with that largest remaining exponent. Every row's exact rational bound, traversal size, finite counterexample just before the least tail, and maximum explored gap are recorded in the JSON receipt. Run `node verify_rational_power_tails.mjs`. These explicit logarithmic-growth sets do not supply an infinite B₃ set of positive lower cubic density.
