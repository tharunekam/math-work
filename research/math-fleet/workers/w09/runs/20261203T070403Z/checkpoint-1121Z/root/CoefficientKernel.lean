import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Coeff

/-!
An exact coefficient-extraction recurrence for a product of nested sums.
This is a research helper for MO 121687, not a proof of that conjecture.
The variables are peeled in the order that appears in only the first remaining sum.
-/

namespace MO121687.CoefficientKernel

open MvPolynomial
open scoped BigOperators

noncomputable section

def sumVars (n : ℕ) : MvPolynomial (Fin n) ℚ := ∑ i, X i

def tower : (n : ℕ) → (Fin n → ℕ) → MvPolynomial (Fin n) ℚ
  | 0, _ => 1
  | n + 1, e => sumVars (n + 1) ^ e 0 *
      rename Fin.succ (tower n (fun i => e i.succ))

def coefficient : (n : ℕ) → ℕ → (Fin n → ℕ) → (Fin n →₀ ℕ) → ℕ
  | 0, a, _, _ => if a = 0 then 1 else 0
  | n + 1, a, e, m => (a + e 0).choose (m 0) *
      coefficient n (a + e 0 - m 0) (fun i => e i.succ) m.tail

theorem split_sumVars (n : ℕ) :
    finSuccEquiv ℚ n (sumVars (n+1)) =
      Polynomial.X + Polynomial.C (sumVars n) := by
  simp [sumVars, Fin.sum_univ_succ, map_add, finSuccEquiv_X_zero,
    finSuccEquiv_X_succ, map_sum]

theorem split_rename {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    finSuccEquiv ℚ n (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

theorem coefficient_step {n : ℕ} (a : ℕ) (e : Fin (n+1) → ℕ)
    (m : Fin n →₀ ℕ) (k : ℕ) :
    (sumVars (n+1)^a * tower (n+1) e).coeff (m.cons k) =
      ((a + e 0).choose k : ℚ) *
      (sumVars n ^ (a + e 0 - k) * tower n (fun i => e i.succ)).coeff m := by
  rw [← finSuccEquiv_coeff_coeff]
  simp only [tower, ← mul_assoc, ← pow_add, map_mul, map_pow,
    split_sumVars, split_rename]
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_add_C_pow]
  rw [mul_right_comm, ← C_eq_coe_nat]
  rw [mul_comm _ (C _), coeff_C_mul]

theorem coefficient_correct (n a : ℕ) (e : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    (sumVars n ^ a * tower n e).coeff m = coefficient n a e m := by
  induction n generalizing a with
  | zero =>
      have hm : m = 0 := Subsingleton.elim _ _
      subst m
      by_cases ha : a = 0
      · simp [ha, coefficient, sumVars, tower]
      · simp [ha, coefficient, sumVars, tower, zero_pow ha]
  | succ n ih =>
      rw [← Finsupp.cons_tail m, coefficient_step]
      rw [ih]
      simp [coefficient]

end
end MO121687.CoefficientKernel

#print axioms MO121687.CoefficientKernel.coefficient_correct
