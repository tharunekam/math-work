import Mathlib.Tactic.NormNum.Prime

/-!
Primality and tag bounds used in the registered Erdős 1052 H3 computation.
These statements exercise both distinct case splits in the assembled proof.
-/

namespace Erdos1052.NumericPrimeCases

theorem seven {p : ℕ}
    (vals : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607) :
    p.Prime := by
  rcases vals with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1

theorem tagBounds {q : ℕ} (h : q = 31 ∨ q = 223 ∨ q = 607) :
    q.Prime ∧ 31 ≤ q ∧ q ≤ 607 := by
  rcases h with rfl|rfl|rfl <;> exact ⟨by norm_num1, by decide, by decide⟩

end Erdos1052.NumericPrimeCases
