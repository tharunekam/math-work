# Three uniformly rough residuals through 97

**Theorem.** For every integer `n ≥ 49,807,516,614,308`, at least three distinct shifts `x = F_s + C_t` have `s ≥ 2`, `t ≥ 1`, `n − x ≥ 3`, and `gcd(n − x, product of primes at most 97) = 1`.

The coefficient packet gives a finite family of distinct shifts with positive integer weights for each `n mod 210`. Every weight belongs to a shift verified against an explicit registered index pair. Each such shift already has `gcd(n − x, 210) = 1`, so only primes from 11 through 97 remain to check.

For each such prime `p`, total the weights separately by `x mod p`. Call the largest total `B_p`. The weights of shifts intercepted by `p` sum to at most `B_p`, since all those shifts belong to `n mod p`. Let `W` be the overall weight and `w_max` the greatest individual weight. At least `ceil((W − sum B_p) / w_max)` distinct shifts remain after taking the union over primes. The exact integer bound is at least three in every one of the 210 classes. The largest shift in the packet is 49,807,516,614,305. This proves the stated bound uniformly for all larger integers.

The command `python3 audit_uniform_rough.py coefficients.json.gz indices.json` performs integer-only verification with the Python standard library. It checks all classes, the explicit original indices, every weight and every maximum. The declared bound counts different shift values irrespective of how many index pairs realize one shift.

The generation search used a normalized mass objective for 209 classes and a unit individual-weight cap for class 85. Integer verification is independent of both numerical optimizations. In a counterexample, each guaranteed residual would be composite with every prime divisor at least 101.
