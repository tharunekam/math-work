import Mathlib

namespace Fleet661

/-- Two roots of the same nonzero projective linear form have zero determinant. -/
theorem direction_pair_same_root {F : Type*} [Field F]
    (a b c d r : F) (h₁ : a + r*b = 0) (h₂ : c + r*d = 0) :
    a*d - b*c = 0 := by
  linear_combination d*h₁ - b*h₂

/-- Two directions in a split quadratic either agree projectively or use opposite roots. -/
theorem direction_pair_two_roots {F : Type*} [Field F]
    (a b c d r s : F)
    (h₁ : (a+r*b)*(a+s*b)=0) (h₂ : (c+r*d)*(c+s*d)=0) :
    a*d-b*c=0 ∨ (a+r*b=0 ∧ c+s*d=0) ∨ (a+s*b=0 ∧ c+r*d=0) := by
  rcases mul_eq_zero.mp h₁ with h₁ | h₁ <;> rcases mul_eq_zero.mp h₂ with h₂ | h₂
  · exact Or.inl (direction_pair_same_root a b c d r h₁ h₂)
  · exact Or.inr (Or.inl ⟨h₁,h₂⟩)
  · exact Or.inr (Or.inr ⟨h₁,h₂⟩)
  · exact Or.inl (direction_pair_same_root a b c d s h₁ h₂)

/-- The exact norm formula for the reflection-symmetric lift. -/
theorem mirror_lift_norm (a b x y : ℤ) :
    (a*x+b*y)^2+(b*x+a*y)^2 =
      (a^2+b^2)*(x^2+y^2)+4*a*b*x*y := by ring

theorem mirror_lift_swap_norm (a b x y : ℤ) :
    (a*x+b*y)^2+(b*x+a*y)^2 =
    (a*y+b*x)^2+(b*y+a*x)^2 := by ring

/-- Gaussian two-column determinant identity (real and imaginary coordinates). -/
theorem short_gaussian_lagrange_identity (a b c d e f g h : ℤ) :
    (a^2+b^2+c^2+d^2)*(e^2+f^2+g^2+h^2) =
      (a*e+b*f+c*g+d*h)^2+(a*f-b*e+c*h-d*g)^2+
      (a*g-b*h-c*e+d*f)^2+(a*h+b*g-c*f-d*e)^2 := by ring

theorem mirror_lift_primitive_controls (a b : ℤ) :
    (a+2*b)^2+(b+2*a)^2-5*(a^2+b^2)=8*a*b := by ring

theorem direction_pair_count (n d k : ℕ) (h₁ : n ≤ d) (h₂ : d ≤ 2*k) :
    n ≤ 2*k := h₁.trans h₂

end Fleet661
