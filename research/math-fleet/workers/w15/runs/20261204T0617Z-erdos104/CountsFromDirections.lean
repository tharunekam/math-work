import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Numerical consequences of direction and pair-sum budgets

The geometric idea is attributed to Left to Solve note 759244.
These theorems are conditional helpers, not a proof of Erdős 104.
In an application, `n` is the number of points, `m` the number of
3-rich unit circles, and `d` the number of radial directions.
The pair-sum coverage hypothesis is a genuine additional restriction.
-/

namespace Erdos104Research

theorem quadratic_budget_of_direction_budgets
    {n m d : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hinc : 3 * m ≤ n * d) (hpair : d ^ 2 ≤ 2 * n + 2 * d) :
    9 * m ^ 2 ≤ 6 * n * m + 2 * n ^ 3 := by
  have hscaled := mul_le_mul_of_nonneg_left hpair (sq_nonneg n)
  by_cases h : 2 * n ≤ n * d + 3 * m
  · have hprod := mul_nonneg (sub_nonneg.mpr hinc) (sub_nonneg.mpr h)
    nlinarith
  · have hnd : 0 ≤ n * d := mul_nonneg hn hd
    have hsmall : 3 * m ≤ 2 * n := by linarith
    have hprod := mul_nonneg hm (sub_nonneg.mpr hsmall)
    have hn3 : 0 ≤ n ^ 3 := pow_nonneg hn 3
    nlinarith

theorem square_budget_of_quadratic_budget
    {n m : ℝ} (h : 9 * m ^ 2 ≤ 6 * n * m + 2 * n ^ 3) :
    9 * m ^ 2 ≤ 4 * n ^ 2 * (n + 1) := by
  nlinarith [sq_nonneg (3 * m - 2 * n)]

theorem square_budget_of_direction_budgets
    {n m d : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hinc : 3 * m ≤ n * d) (hpair : d ^ 2 ≤ 2 * n + 2 * d) :
    9 * m ^ 2 ≤ 4 * n ^ 2 * (n + 1) :=
  square_budget_of_quadratic_budget
    (quadratic_budget_of_direction_budgets hn hm hd hinc hpair)

theorem multiplier_bound_of_square_budget
    {n m k : ℝ} (hn : 1 ≤ n)
    (hkn : k ^ 2 ≤ n)
    (h : 9 * m ^ 2 ≤ 4 * n ^ 2 * (n + 1)) :
    k * m ≤ n ^ 2 := by
  have hn0 : 0 ≤ n := by linarith
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg k)
  have h2 := mul_le_mul_of_nonneg_right hkn
    (mul_nonneg (sq_nonneg n) (by linarith : 0 ≤ n + 1))
  have h3 : n + 1 ≤ 2 * n := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hn0 3)
  by_contra hbad
  have hlt : n ^ 2 < k * m := lt_of_not_ge hbad
  have hsq := mul_self_lt_mul_self (sq_nonneg n) hlt
  nlinarith [sq_nonneg (n ^ 2)]

theorem isLittleO_sq_of_square_budget
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n)
    (h : ∀ n : ℕ, 9 * (m n) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) :
    m =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  apply Asymptotics.isLittleO_iff_nat_mul_le.mpr
  intro k
  filter_upwards [Filter.eventually_ge_atTop (max 1 (k ^ 2))] with n hn
  rw [Real.norm_of_nonneg (hm n), Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  apply multiplier_bound_of_square_budget
  · exact_mod_cast (le_max_left 1 (k ^ 2)).trans hn
  · exact_mod_cast (le_max_right 1 (k ^ 2)).trans hn
  · exact h n

theorem isLittleO_sq_of_direction_budgets
    (m d : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (hd : ∀ n, 0 ≤ d n)
    (hinc : ∀ n : ℕ, 3 * m n ≤ (n : ℝ) * d n)
    (hpair : ∀ n : ℕ, (d n) ^ 2 ≤ 2 * (n : ℝ) + 2 * d n) :
    m =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) :=
  isLittleO_sq_of_square_budget m hm fun n =>
    square_budget_of_direction_budgets (Nat.cast_nonneg n) (hm n) (hd n)
      (hinc n) (hpair n)

#print axioms quadratic_budget_of_direction_budgets
#print axioms square_budget_of_quadratic_budget
#print axioms square_budget_of_direction_budgets
#print axioms multiplier_bound_of_square_budget
#print axioms isLittleO_sq_of_square_budget
#print axioms isLittleO_sq_of_direction_budgets

end Erdos104Research
