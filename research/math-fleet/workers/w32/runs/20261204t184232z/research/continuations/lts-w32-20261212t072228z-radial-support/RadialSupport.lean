import Mathlib

namespace W32RadialSupport

-- Research-only elementary interfaces; not yet compiled.
theorem equal_real_unit_imaginary (x y z : ℝ)
    (h₁ : x^2 + y^2 = 1) (h₂ : x^2 + z^2 = 1) :
    y = z ∨ y = -z := by
  have h : (y-z)*(y+z) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

theorem rectangle_radius (Q P T a b R : ℝ)
    (hQ : 0 < Q) (hP : 0 < P) (hT : 0 < T)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : Q ≤ 2*a*P) (h₂ : Q ≤ 2*b*T)
    (h₃ : P*T ≤ Q) (h₄ : a*b ≤ R) :
    Q ≤ 4*R := by
  have hab : 0 ≤ a*b := mul_nonneg ha hb
  have hh := mul_le_mul h₁ h₂ hQ.le (by positivity : 0 ≤ 2*b*T)
  have hbound := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 4*(a*b) by positivity)
  have hbound' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 4)) hQ.le
  have hsq : Q*Q ≤ (4*R)*Q := by
    calc
      Q*Q ≤ (2*a*P)*(2*b*T) := hh
      _ = (4*(a*b))*(P*T) := by ring
      _ ≤ (4*(a*b))*Q := hbound
      _ ≤ (4*R)*Q := hbound'
  exact (mul_le_mul_right hQ).mp hsq

end W32RadialSupport
