import Mathlib

namespace Erdos552

theorem reflection_even_variance (a l : ℝ) :
    8*(l*a^2+l*(l-1)*a+l*(l-1)*(2*l-1)/6) =
      8*l*(a+(l-1)/2)^2 + (2/3)*l*(l^2-1) := by ring

theorem reflection_even_alt_variance (a l : ℝ) :
    8*(l*a^2+l*(l-1)*a+l*(l-1)*(2*l-1)/6) - 4*a^2+4*(a+l)^2 =
      8*l*(a+l/2)^2 + (2/3)*l*(l^2+2) := by ring

theorem reflection_odd_variance (a l : ℝ) :
    (2*l+1)*(8*(l*a^2+l*(l-1)*a+l*(l-1)*(2*l-1)/6)+4*(a+l)^2
      - ((2/3)*l*(l^2-1)+(2/3)*(l+1)*((l+1)^2-1))/2) =
      4*((2*l+1)*a+l^2)^2+l*(l+1) := by ring

theorem reflection_integer_gap (l m : ℤ) :
    0 ≤ (l-m)*(l-m-1) := by
  by_cases h : l ≤ m
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem reflection_even_support (l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hgap : 0 ≤ (l-m)*(l-m-1)) :
    2*l*m*(m+1)-(2/3)*m*(m+1)*(2*m+1) ≤ (2/3)*l*(l^2-1) := by
  have h := mul_nonneg hgap (show 0 ≤ l+2*m+1 by linarith)
  nlinarith only [h]

theorem reflection_odd_support (l m E : ℝ) (hl : 0 ≤ l)
    (h₁ : 2*l*m*(m+1)-(2/3)*m*(m+1)*(2*m+1) ≤ (2/3)*l*(l^2-1))
    (h₂ : 2*(l+1)*m*(m+1)-(2/3)*m*(m+1)*(2*m+1) ≤ (2/3)*(l+1)*((l+1)^2-1))
    (hE : ((2/3)*l*(l^2-1)+(2/3)*(l+1)*((l+1)^2-1))/2 ≤ E) :
    (2*l+1)*m*(m+1)-(2/3)*m*(m+1)*(2*m+1) ≤ E := by
  linarith only [h₁,h₂,hE]

theorem reflection_nearest_coefficient (s t e : ℝ)
    (he : e ≤ 3/2) (h : 6-10*(s+t) ≤ e) :
    9/20 ≤ s+t ∧ (9/40 ≤ s ∨ 9/40 ≤ t) := by
  constructor
  · linarith
  · by_contra hn
    push_neg at hn
    linarith [hn.1, hn.2]

end Erdos552

#print axioms Erdos552.reflection_even_variance
#print axioms Erdos552.reflection_even_alt_variance
#print axioms Erdos552.reflection_odd_variance
#print axioms Erdos552.reflection_integer_gap
#print axioms Erdos552.reflection_even_support
#print axioms Erdos552.reflection_odd_support
#print axioms Erdos552.reflection_nearest_coefficient
