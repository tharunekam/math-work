import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! The original stripped Euler balance on a support of at most six odd primes. -/

namespace ResidualEffectiveBound

/-- The stripped Euler equation for a finite set of at most six distinct odd primes. -/
def sixPrimeResidual4d7f (N k₀ a : ℕ) (S : Finset ℕ) : Prop :=
  k₀ ≤ a + 1 ∧ S.card ≤ 6 ∧ (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧
    (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1 - k₀) * N * ∏ p ∈ S, p

end ResidualEffectiveBound
