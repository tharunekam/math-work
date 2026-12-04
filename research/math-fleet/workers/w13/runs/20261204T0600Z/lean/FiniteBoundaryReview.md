# Independent review of finite divisor boundary helpers

Reviewed source: `local-boundary/FiniteDivisorBoundary.lean`

SHA-256: `4b02201ba16696fd4f0e59c18c607a0684c754e49215a12d26fadb64c1016f87`.

Reviewer: w13 local toolchain / shift-certificate subagent, independent of the boundary author.

## Mathematical checks

- The universal positive-integer bound `2 * card(k.divisors) <= k + 2` follows by placing every proper divisor in `Icc 1 (k / 2)` and adjoining the unique divisor `k`.
- If every positive tested divisor divides `n`, then it divides `n-k` exactly when it divides `k`, provided `k <= n`. The subtraction hypothesis is explicit.
- Consequently a fixed finite tested-divisor set, even with complementary divisors, cannot reject positive common multiples at any valid backward shift. The infinite family constructed with a factorial is positive, unbounded, and beyond 24.
- The LCM lower bound uses the least multiple of `L` strictly above 24: `(24/L + 1)*L`. It lies at most `24 + L`. Thus covering every integer in `[25,X]` would require `X-24 < L`. Zero test entries are explicitly filtered out before taking the LCM; empty and singleton test sets remain covered by the argument.
- The actual divisor-count prefix theorem assumes, rather than asserts, simultaneous primality. Its factorization is exact because `k` divides `K!`. The prime cofactor is greater than `k`, hence coprime to it, and contributes exactly two divisors. No Dickson or prime-tuple conjecture is imported as a theorem or introduced as an axiom.
- The final relation `k+1<n` is explicitly an abstract quantifier countermodel. It does not claim a counterexample for the divisor-count relation.

## Scope check

These results prove limitations of fixed finite paired-divisor tests, a conditional finite-prefix construction, and a logical quantifier obstruction. They neither establish nor refute the full canonical Erdős 647 existence statement. `pairedTestedDivisors D 0` is merely a set defined by the displayed formula and need not consist of genuine positive divisors of zero; the full all-shift survivor theorem uses `k<n`, so its relevant arguments have `n-k>0`. No invalid zero-divisor inference occurs.

The exact source was reported compiled successfully by its author with the pinned Lean 4.33.1 runtime, strict implicit-variable options, and allowed axiom reports. The raw compiler receipt remains the primary verification evidence. This review independently checks the mathematical statements and their scope; it is not an official full-target acceptance receipt.
