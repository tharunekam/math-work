import Mathlib

namespace Fleet661Diffuse

theorem transverse_small_wing (x y t : ℝ)
    (ht : t ≤ 1 / 16) (hxy : 2 * x * y ≤ t) :
    x ≤ 3 / 16 ∨ y ≤ 3 / 16 := by
  by_contra! h
  rcases h with ⟨hx, hy⟩
  have h₁ : (3 / 16 : ℝ) * (3 / 16) < x * (3 / 16) :=
    mul_lt_mul_of_pos_right hx (by norm_num)
  have h₂ : x * (3 / 16) < x * y :=
    mul_lt_mul_of_pos_left hy (by linarith)
  linarith

theorem outside_mass_bound (e a b : ℝ)
    (hb : 0 ≤ b) (ha : 1 / 2 ≤ a) (h : a * b ≤ e) :
    b ≤ 2 * e := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb]

theorem joint_defect_bound (e a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 2 * e)
    (hb' : b ≤ 2 * e) (he : e ≤ 1 / 64)
    (h : a * (3 / 4 - b) + b * (3 / 4 - a) ≤ e) :
    (23 / 32 : ℝ) * (a + b) ≤ e := by
  have h₁ := mul_nonneg ha (sub_nonneg.mpr hb')
  have h₂ := mul_nonneg hb (sub_nonneg.mpr ha')
  have h₃ := mul_nonneg (add_nonneg ha hb) (sub_nonneg.mpr he)
  nlinarith

theorem secant_linearization (a b c e x y u v : ℤ)
    (h : (c - (a*x-b*y))^2 + (e - (a*y+b*x))^2 =
         (c - (a*u-b*v))^2 + (e - (a*v+b*u))^2) :
    (a^2+b^2) * ((x^2+y^2)-(u^2+v^2)) =
      2*((a*c+b*e)*(x-u)+(a*e-b*c)*(y-v)) := by
  linear_combination h

theorem secant_modulus (a b c e x y u v : ℤ)
    (h : (c - (a*x-b*y))^2 + (e - (a*y+b*x))^2 =
         (c - (a*u-b*v))^2 + (e - (a*v+b*u))^2) :
    (a^2+b^2) ∣ 2*((a*c+b*e)*(x-u)+(a*e-b*c)*(y-v)) := by
  exact ⟨(x^2+y^2)-(u^2+v^2), (secant_linearization a b c e x y u v h).symm⟩

end Fleet661Diffuse
