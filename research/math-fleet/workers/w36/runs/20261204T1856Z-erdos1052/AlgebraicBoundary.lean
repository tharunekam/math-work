import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MathFleet.W36.AlgebraicBoundary

/-- The endpoint factors telescope for a consecutive interval. -/
theorem interval_product_identity (a b : ℕ) (hab : a ≤ b) :
    a * (∏ q ∈ Finset.Ico a b, (q + 1)) =
      b * (∏ q ∈ Finset.Ico a b, q) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      rw [Finset.prod_Ico_succ_top hab, Finset.prod_Ico_succ_top hab]
      calc
        a * ((∏ q ∈ Finset.Ico a b, (q + 1)) * (b + 1)) =
            (a * (∏ q ∈ Finset.Ico a b, (q + 1))) * (b + 1) := by ring
        _ = (b * (∏ q ∈ Finset.Ico a b, q)) * (b + 1) := by rw [ih]
        _ = (b + 1) * ((∏ q ∈ Finset.Ico a b, q) * b) := by ring

/-- The bare positive-factor balance has solutions of arbitrary cardinality. -/
theorem interval_balance (m : ℕ) (hm : 0 < m) :
    (∏ q ∈ Finset.Ico m (2 * m), (q + 1)) =
      2 * (∏ q ∈ Finset.Ico m (2 * m), q) := by
  apply Nat.eq_of_mul_eq_mul_left hm
  calc
    m * (∏ q ∈ Finset.Ico m (2 * m), (q + 1)) =
        (2 * m) * (∏ q ∈ Finset.Ico m (2 * m), q) :=
      interval_product_identity m (2 * m) (by omega)
    _ = m * (2 * (∏ q ∈ Finset.Ico m (2 * m), q)) := by ring

/-- A uniform cardinality bound is false after discarding the prime-power structure.
This is not a statement about unitary perfect natural numbers. -/
theorem no_uniform_bound_for_positive_factor_balance :
    ¬ ∃ K : ℕ, ∀ s : Finset ℕ,
      (∀ q ∈ s, 0 < q) →
      (∏ q ∈ s, (q + 1)) = 2 * (∏ q ∈ s, q) → s.card ≤ K := by
  rintro ⟨K, hK⟩
  have h := hK (Finset.Ico (K + 2) (2 * (K + 2)))
    (fun q hq => by have := (Finset.mem_Ico.mp hq).1; omega)
    (interval_balance (K + 2) (by omega))
  rw [Nat.card_Ico] at h
  omega

end MathFleet.W36.AlgebraicBoundary

#print axioms MathFleet.W36.AlgebraicBoundary.interval_product_identity
#print axioms MathFleet.W36.AlgebraicBoundary.interval_balance
#print axioms MathFleet.W36.AlgebraicBoundary.no_uniform_bound_for_positive_factor_balance
