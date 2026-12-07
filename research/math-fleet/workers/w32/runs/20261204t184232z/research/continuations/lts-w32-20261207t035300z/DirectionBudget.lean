import Mathlib

namespace Fleet661

/-- A common primitive linear congruence forces a determinant congruence. -/
theorem direction_budget_det_linear (R : Type*) [CommRing R]
    (a b x y u v : R) (h₁ : a*x+b*y=0) (h₂ : a*u+b*v=0) :
    a*(x*v-y*u)=0 := by
  linear_combination v*h₁-y*h₂

theorem direction_budget_det_unit (R : Type*) [CommRing R]
    (a b x y u v : R) (ha : IsUnit a)
    (h₁ : a*x+b*y=0) (h₂ : a*u+b*v=0) :
    x*v-y*u=0 := by
  obtain ⟨w,rfl⟩ := ha
  have h := direction_budget_det_linear R (↑w : R) b x y u v h₁ h₂
  have hw : (↑w⁻¹ : R) * (↑w : R) = 1 := by simp
  calc
    x*v-y*u = (↑w⁻¹ : R) * ((↑w : R) * (x*v-y*u)) := by
      rw [← mul_assoc,hw,one_mul]
    _ = 0 := by rw [h,mul_zero]

/-- Coarse weighted two-class agreement bound, in doubled-count form. -/
theorem direction_budget_balanced_pair_algebra (m a : ℝ) :
    2*(a*(a-1)+(m-a)*(m-a-1)) ≥ m*(m-2) := by nlinarith [sq_nonneg (2*a-m)]

theorem direction_budget_log_ratio (m D C : ℝ)
    (h : 0 < D-2*C) (hb : (m-2)*D ≤ 2*(m-1)*C) :
    m ≤ 2*(D-C)/(D-2*C) := by
  apply (le_div_iff₀ h).2
  nlinarith only [hb]

end Fleet661
