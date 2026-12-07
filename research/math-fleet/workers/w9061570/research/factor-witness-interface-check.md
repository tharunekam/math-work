# Exact prime-factor reconstruction interface

At pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Mathlib/Data/Nat/Factors.lean has Git blob 292355d305be37499c8415d15b430aa241132c9b. Its Nat.primeFactorsList_unique accepts the product equation in the same direction as FactorWitness.lean. The reconstruction now uses that exact equation. Removing the redundant fallback avoids an unreachable-branch warning. The complete Mathlib-dependent module awaits its already queued hosted kernel job.

https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Factors.lean
