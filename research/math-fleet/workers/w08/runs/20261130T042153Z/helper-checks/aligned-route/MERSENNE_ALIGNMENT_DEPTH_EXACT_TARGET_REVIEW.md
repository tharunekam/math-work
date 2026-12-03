# Independent review: Mersenne alignment supplies prime-power depth
+
+**PASS: independent ordinary mathematics, exact-source fidelity, named guard,
+and deployed adapter policy/assembly review. No Lean compilation is claimed.**
+
+The reviewed source is `MersenneAlignmentDepth.lean` at SHA256
+`6c78e8b2eee29cd2a6f85718177b7ea8f5ab0305e8e314168b2a6d1fb4f816c9` (5508 bytes). Its named guard is
+`MersenneAlignmentDepth.guard.lean` at SHA256 `f3a8d20cc000cb9d7e23e91453fbbb6d0f61223063c50ad3c9e65e7a3c6611c7` (556 bytes).
+The author files were not changed.
+
+## Mathematical statement
+
+Let the modulus be `L! / 2^(s-1)` times the product of primes in `(L/2,L]`.
+Assume the binary valuation budget `s-1 <= v2(L!)`, the strict depth bound
+`L < 2^(v2(L!)-(s-1))`, and divisibility of `N+1` by that modulus.
+The theorem supplies, for every prime `p <= L`, some exponent `a` for which
+`p^a` divides `N+1` and `L < p^a`.
+
+For `p=2`, the budget gives an exact factorial split. Its quotient is nonzero,
+so taking the two-adic valuation is valid and gives the remaining exponent.
+The power-divisibility criterion, multiplication by the extra-prime product,
+and the original alignment provide the required divisor of `N+1`.
+For odd primes, the existing helper supplies exponent
+`max(vp(L!), log_p(L)+1)` in the modulus. Its logarithmic term ensures strict
+size beyond `L`; transitivity transfers divisibility to `N+1`.
+
+## Reused source and scope
+
+All three private helpers (`two_rows_dvd_factorial`, `factorial_split`,
+`small_pow_odd`) were independently extracted and compared to Git blob
+`dc5d6dd8b3463f8d5600dea352d6ee35bd440c63`, deep R4 source at repository pin
+`3b6b263ff8e2e361638a5e5ba920cb7989d174dc`. Each matches after whitespace
+normalization and the declared variable rename `k` to `s`. They are reused
+mathematics, not three new results. The binary split also follows the existing
+R4 proof and its nonzero side conditions are retained.
+
+The additional Mersenne divisor hypothesis is unnecessary for this depth
+statement; it belongs to the separate carry-payment argument. The theorem
+does not use an open existence assumption, `R4.H2`, or an original conjecture.
+It introduces no hidden positivity assumption on `N` or `s`.
+
+## Guard and remaining verification
+
+The named guard exactly preserves the source type and references its source
+declaration through `_root_`. The unchanged deployed adapter snapshot accepts
+both inputs and their assembly; two actual axiom reports will be required.
+The source imports Mathlib only. Actual Lean compilation and transitive-axiom
+evidence remain pending, so this review is not a kernel verdict or catalog
+closure claim. The theorem completes the interface from the exact deep R4
+modulus to the separately reviewed generic depth and structural-obstruction
+helpers once those source bytes pass compilation.
+