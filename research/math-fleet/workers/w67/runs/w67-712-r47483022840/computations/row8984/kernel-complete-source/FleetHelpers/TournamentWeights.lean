import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FleetHelpers.TournamentWeights

open scoped BigOperators

theorem heavy_bound {a b d : ℝ} (ha : 1/3 ≤ a) (hb : a+b ≤ 1)
    (hscore : d ≤ 2*a*b+(1-a-b)^2+2*b*(1-a-b)) : d ≤ 5/9 := by
  by_cases hhalf : a ≤ 1/2
  · have hprod : 0 ≤ (a-1/3)*(2/3-a) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (b-a)]
  · have hc : 0 ≤ 1-a-b := by linarith
    have hr : 0 ≤ 3*a-1-b := by linarith
    nlinarith [mul_nonneg hc hr, sq_nonneg (2*a-1)]

theorem heavy_strict {a b d : ℝ} (ha : 1/3 < a) (hb : a+b ≤ 1)
    (hscore : d ≤ 2*a*b+(1-a-b)^2+2*b*(1-a-b)) : d < 5/9 := by
  by_cases hhalf : a ≤ 1/2
  · have hprod : 0 < (a-1/3)*(2/3-a) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (b-a)]
  · have hc : 0 ≤ 1-a-b := by linarith
    have hr : 0 ≤ 3*a-1-b := by linarith
    nlinarith [mul_nonneg hc hr, sq_nonneg (2*a-1)]

theorem square_identity {ι : Type*} [Fintype ι] (x b : ι → ℝ) (d : ℝ)
    (mass : ∑ i, x i = 1)
    (orient : 2*(∑ i, x i*b i) = 1-∑ i, (x i)^2)
    (score : d=1-(∑ i, (x i)^3)-3*(∑ i, x i*(b i)^2)) :
    5/9-d = (∑ i, x i*(x i-1/3)^2) + 3*(∑ i, x i*(b i-1/3)^2)
        + (1/3-∑ i, (x i)^2)/3 := by
  have ex : (∑ i, x i*(x i-1/3)^2) =
      (∑ i, (x i)^3) - (2/3)*(∑ i, (x i)^2) + (1/9)*(∑ i, x i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have eb : (∑ i, x i*(b i-1/3)^2) =
      (∑ i, x i*(b i)^2) - (2/3)*(∑ i, x i*b i) + (1/9)*(∑ i, x i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

theorem diffuse_bound {ι : Type*} [Fintype ι] (x b : ι → ℝ) (d : ℝ)
    (hx : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = 1)
    (small : ∀ i, x i ≤ 1/3)
    (orient : 2*(∑ i, x i*b i) = 1-∑ i, (x i)^2)
    (score : d=1-(∑ i, (x i)^3)-3*(∑ i, x i*(b i)^2)) : d ≤ 5/9 := by
  have hsq : (∑ i, (x i)^2) ≤ 1/3 := calc
    (∑ i, (x i)^2) ≤ ∑ i, (1/3)*x i := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq] using mul_le_mul_of_nonneg_right (small i) (hx i)
    _ = 1/3 := by rw [← Finset.mul_sum, mass, mul_one]
  have sx : 0 ≤ ∑ i, x i*(x i-1/3)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (sq_nonneg _))
  have sb : 0 ≤ ∑ i, x i*(b i-1/3)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (sq_nonneg _))
  linarith [square_identity x b d mass orient score]

end FleetHelpers.TournamentWeights
