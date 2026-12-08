import Mathlib

namespace MathFleet.W104.CubicIsotropicIncidence

variable {K : Type*} [Field K]

/-- Algebraic core of the at-most-two admissible directions argument.
    This is only a research helper, not an A401119 solution. -/
theorem quadratic_at_most_two (c b h j l : K)
    (hh : c * h^2 + h + b = 0)
    (hj : c * j^2 + j + b = 0)
    (hl : c * l^2 + l + b = 0) :
    h = j ∨ h = l ∨ j = l := by
  by_cases e₁ : h = j
  · exact Or.inl e₁
  by_cases e₂ : h = l
  · exact Or.inr (Or.inl e₂)
  right
  right
  have p₁ : (h-j) * (c*(h+j)+1) = 0 := by
    linear_combination hh - hj
  have p₂ : (h-l) * (c*(h+l)+1) = 0 := by
    linear_combination hh - hl
  have z₁ : c*(h+j)+1 = 0 :=
    (mul_eq_zero.mp p₁).resolve_left (sub_ne_zero.mpr e₁)
  have z₂ : c*(h+l)+1 = 0 :=
    (mul_eq_zero.mp p₂).resolve_left (sub_ne_zero.mpr e₂)
  have p₃ : c*(j-l) = 0 := by
    linear_combination z₁ - z₂
  rcases mul_eq_zero.mp p₃ with hc | hjl
  · simp [hc] at z₁
  · exact sub_eq_zero.mp hjl

/-- A pair of distinct direction ratios determines both the quadratic
    coefficient and constant term. No characteristic assumption is needed
    for these two symmetric identities. -/
theorem distinct_roots_coefficients (c b h j : K)
    (hne : h ≠ j)
    (hh : c*h^2 + h + b = 0)
    (hj : c*j^2 + j + b = 0) :
    c*(h+j) = -1 ∧ b = c*h*j := by
  have p : (h-j)*(c*(h+j)+1)=0 := by
    linear_combination hh - hj
  have z : c*(h+j)+1=0 :=
    (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr hne)
  constructor
  · linear_combination z
  · linear_combination hh - h*z

end MathFleet.W104.CubicIsotropicIncidence
