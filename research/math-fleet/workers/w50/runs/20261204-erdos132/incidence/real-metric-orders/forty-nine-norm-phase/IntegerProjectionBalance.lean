import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators
namespace Erdos132.F49IntegerProjection

lemma consecutive_product (t : ℤ) : 0 ≤ t * (t - 1) := by
  by_cases h : t ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- Integer counts on seven parallel lines improve the real Cauchy bound by
the remainder correction. This form needs no positivity assumption on the counts. -/
theorem seven_balance (f : Fin 7 → ℤ) (q r : ℤ)
    (sum_eq : (∑ j, f j) = 7*q + r) :
    (7*q + r)^2 + r*(7-r) ≤ 7 * ∑ j, (f j)^2 := by
  have good : 0 ≤ ∑ j, (f j - q) * ((f j - q) - 1) :=
    Finset.sum_nonneg (fun j _ => consecutive_product (f j - q))
  have term (j : Fin 7) : (f j - q) * ((f j - q) - 1) =
      (f j)^2 - (2*q+1) * f j + (q^2+q) := by ring
  have expand : (∑ j, (f j - q) * ((f j - q) - 1)) =
      (∑ j, (f j)^2) - (2*q+1) * (∑ j, f j) + 7 * (q^2+q) := by
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [nsmul_eq_mul]
  rw [expand, sum_eq] at good
  nlinarith only [good]

theorem seven_balance_mod (f : Fin 7 → ℤ) :
    (∑ j, f j)^2 + ((∑ j, f j) % 7) * (7 - (∑ j, f j) % 7)
      ≤ 7 * ∑ j, (f j)^2 := by
  let s := ∑ j, f j
  have split : s = 7 * (s / 7) + s % 7 := by omega
  have h := seven_balance f (s / 7) (s % 7) split
  rw [← split] at h
  exact h

#print axioms consecutive_product
#print axioms seven_balance
#print axioms seven_balance_mod
end Erdos132.F49IntegerProjection
