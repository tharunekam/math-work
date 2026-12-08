# Cofactor verification for session sess-20261208-0624-a091

The remaining full-module obligations are the all-level theorem for the exponent of 53 and the original Dirichlet/reciprocity proof of the binary obstruction. The [hosted run](https://github.com/tharunekam/math-work/actions/runs/47995882137) carries both original proof files. Its canonical upstream base is `14ebec77f56fa7c0ff364ff67653f77ea794cd93`. Formal Conjectures is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean to 4.33.1.

| Working source | SHA-256 |
| --- | --- |
| `lemmas/CoprimeCofactorObstructions.lean` | `a7881e122dc3b92294914e9c6e16e9ae591df632d930db1160f0c3ebe74be8ac` |
| `lemmas/BinaryCofactorObstructions.lean` | `70c54c26182d3cb5eebb3eef1c9f21db36f8145d0aec5f6698b9264a3f062836` |

The first narrow run completed elaboration of the progression and reciprocity declarations with two remaining goals, both `Nat.Prime 53`. These occurred at the literal prime in the finite set of parameters and the `Fact (Nat.Prime 53)` instance. The exact diagnostics are in `seed-first.log`. The diagnostic source `SeedProgression.lean` replaces those two uses of `norm_num` with `decide +kernel` and omits the heavy W154 downstream imports. Reproduce in the pinned Lake environment with `lean -j1 -DwarningAsError=true -o SeedProgression.olean SeedProgression.lean`, then use `leanchecker -v SeedProgression` once it compiles. A narrow check covers only the two declarations in that source. The complete-module runner has its own inputs and must produce its own receipts.

The working branch also contains independently checked [arbitrarily large forbidden primes](../binary-odd-divisor-classes/DensityFreshPrimes.lean) and [arbitrarily late gaps on every positive-step arithmetic progression](../binary-odd-divisor-classes/DensityGaps.lean) for the exact divisor restriction. Their application to realized ordinary binary half-exponents uses the separately staged `ErdosHalfExponentDensity.lean`. Neither result settles the repeated-53 exponent at every dyadic level.
