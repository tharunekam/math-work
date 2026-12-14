import Mathlib

namespace Erdos552

theorem reflection_triangle_even (l f : ℝ)
    (hf : 8*l-12+4*|l-2| ≤ f) :
    |2-l| ≤ f+2*l-8*l+8 := by
  have h : -(l-2) ≤ |l-2| := neg_le_abs _
  have h' : l-2 ≤ |l-2| := le_abs_self _
  rw [abs_sub_comm]
  linarith

theorem reflection_triangle_odd_support (l f g : ℝ)
    (hf : 8*l-12+4*|l-2| ≤ f)
    (hg : 8*(l+1)-12+4*|l+1-2| ≤ g) :
    4*(2*l+1)-10 ≤ (f+g)/2 := by
  have h : 1 ≤ |l-2|+|l+1-2| := by
    linarith only [neg_le_abs (l-2), le_abs_self (l+1-2)]
  linarith

theorem reflection_triangle_odd (v c k : ℝ)
    (hv : 2/3 ≤ v) (hk : 1 ≤ k) :
    |1-v+c| ≤ v+4*k*c^2 := by
  have hp := mul_nonneg (show 0 ≤ k-1 by linarith) (sq_nonneg c)
  have h1 : c ≤ 1/4+c^2 := by nlinarith [sq_nonneg (c-1/2)]
  have h2 : -c ≤ 1/4+c^2 := by nlinarith [sq_nonneg (c+1/2)]
  apply abs_le.mpr
  constructor <;> nlinarith only [hv,hp,h1,h2,sq_nonneg c]

theorem reflection_triangle_singleton (c : ℝ) :
    |1+c| ≤ 6+4*c^2 := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (c-1/2),sq_nonneg (c+1/2)]

theorem reflection_triangle_ratio (l : ℝ) (hl : 1 ≤ l) :
    2/3 ≤ l*(l+1)/(2*l+1) := by
  apply (le_div_iff₀ (show 0 < 2*l+1 by linarith)).2
  nlinarith [sq_nonneg (l-1)]

theorem reflection_triangle_budget (s t e a rho q : ℝ)
    (he : e ≤ 3/2-2*a)
    (h : |s-(1-rho)/2| ≤ e-4+4*s+6*t)
    (hs : s ≤ q) (ht : t ≤ q) :
    (3+2*a-rho/2)/11 ≤ q ∧ (2+2*a+rho/2)/9 ≤ q := by
  have hh := abs_le.mp h
  constructor <;> linarith only [he,hh.1,hh.2,hs,ht]

end Erdos552

#print axioms Erdos552.reflection_triangle_even
#print axioms Erdos552.reflection_triangle_odd_support
#print axioms Erdos552.reflection_triangle_odd
#print axioms Erdos552.reflection_triangle_singleton
#print axioms Erdos552.reflection_triangle_ratio
#print axioms Erdos552.reflection_triangle_budget
