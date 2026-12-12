import Mathlib

namespace Fleet661FarCircle
theorem determinant_mul (a b x y u v : ℤ) :
    (a*x-b*y)*(b*u+a*v)-(b*x+a*y)*(a*u-b*v) =
      (a^2+b^2)*(x*v-y*u) := by ring

theorem kernel_det {F : Type*} [Field F] (a b x y u v : F)
    (hne : a ≠ 0 ∨ b ≠ 0) (h₁ : a*x+b*y=0) (h₂ : a*u+b*v=0) :
    x*v-y*u=0 := by
  rcases hne with ha | hb
  · have h : a*(x*v-y*u)=0 := by linear_combination v*h₁-y*h₂
    exact (mul_eq_zero.mp h).resolve_left ha
  · have h : b*(x*v-y*u)=0 := by linear_combination x*h₂-u*h₁
    exact (mul_eq_zero.mp h).resolve_left hb

theorem heron_bound (x y z : ℝ) :
    3*(2*x*y+2*y*z+2*z*x-x^2-y^2-z^2) ≤ (x+y+z)^2 := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]

theorem centroid_identity (a b c : ℝ) :
    (a-b)^2+(b-c)^2+(c-a)^2 = 3*(a^2+b^2+c^2)-(a+b+c)^2 := by ring

theorem parity_det (a b c d : ℤ) :
    (4:ℤ) ∣ (2*a)*(2*d)-(2*b)*(2*c) := by
  refine ⟨a*d-b*c, ?_⟩
  ring
end Fleet661FarCircle
