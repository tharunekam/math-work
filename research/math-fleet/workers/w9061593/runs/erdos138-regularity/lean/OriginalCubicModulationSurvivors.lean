import Mathlib

namespace E138Regularity.Higher

/-- The two independent finite physical modulations kill all choices except
the constant and the two alternating cubic phase terms. -/
theorem original_cubic_modulation_signs (b v e₀ e₁ e₂ e₃ : ℤ)
    (bp : 0<b) (vp : 0<v) (distinct : b≠v) (left : b<2*v) (right : v<2*b)
    (a₀ : -1≤e₀) (z₀ : e₀≤1) (a₁ : -1≤e₁) (z₁ : e₁≤1)
    (a₂ : -1≤e₂) (z₂ : e₂≤1) (a₃ : -1≤e₃) (z₃ : e₃≤1)
    (constant : e₀+e₁+e₂+e₃=0) (linear : b*(e₁+e₃)+v*(e₂+e₃)=0) :
    e₀=e₃ ∧ e₁= -e₃ ∧ e₂= -e₃ := by
  interval_cases e₀ <;> interval_cases e₁ <;> interval_cases e₂ <;> interval_cases e₃ <;>
    norm_num at * <;> omega

/-- The surviving alternating third-degree phase has the exact linear slope
six times the product of the two genuine digit increments. -/
theorem original_cubic_second_difference {K : Type*} [CommRing K] (c b u v : K) :
    c*b^3-c*(b+u)^3-c*(b+v)^3+c*(b+u+v)^3 =
      6*c*u*v*b+3*c*u*v*(u+v) := by ring

end E138Regularity.Higher
