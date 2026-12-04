# A uniform bound for rough Hou–Zeng residuals

**Theorem.** Every integer `n ≥ 49,807,516,614,308` has at least three distinct integers `x = F_s + C_t` with `s ≥ 2`, `t ≥ 1`, `n − x ≥ 3`, and no prime at most 73 dividing `n − x`. In particular each of these residuals is odd.

Fix the residue `r` of `n` modulo 30. The corresponding entry in `coefficients.json` gives a finite set of distinct shifts with positive integer weights `w(x)`. The integer verifier enumerates the registered Fibonacci and Catalan indices, checks every supplied shift and verifies `gcd(r − x, 30) = 1`. The largest shift in the entire family is 49,807,516,614,305, so every selected residual is at least three throughout the stated range.

For each prime `p` from 7 to 73, partition the shifts by their residue modulo `p`. Write `B_p` for the greatest weight of a part. The shifts whose residual is divisible by `p` lie in a single part, the one indexed by `n mod p`. Thus the total weight of all shifts intercepted by any of these primes is at most the sum of the `B_p`. The primes 2, 3 and 5 intercept no selected shift.

If `W` denotes the sum of the shift weights and `w_max` their largest individual value, at least `ceil((W − sum B_p)/w_max)` distinct shifts survive. The verifier evaluates this integer bound for each of the 30 residue classes. Its minimum is three, attained in class 21 modulo 30. This proves the assertion.

The index file supplies one explicit registered pair for every distinct shift used across all 30 classes. Multiplicities of index pairs are not used in the weights or in the bound.

Run `python3 audit_uniform_rough.py coefficients.json indices.json` for independent integer-only verification. The numerical optimization used to find the weights plays no role in the verification. All coefficients appear as integers. For an originating search replay, use `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 rough_family.py 50000000000001 30 73 3 replay73` with SciPy and SymPy available. Different optimizers may select different feasible weights.

For a counterexample above the threshold, each of the three residuals the theorem guarantees would have to be composite with every prime divisor at least 79. The theorem does not establish the primality of any residual.
