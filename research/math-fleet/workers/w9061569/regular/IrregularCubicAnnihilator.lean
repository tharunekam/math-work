import Mathlib

namespace Erdos552

/-- Exact trace elimination without assuming that the principal root is the degree. -/
theorem irregular_cubic_annihilator_trace (N s l a b c g t p d0 d1 : ℝ)
    (hb : b = l*g/s - p - a*t/s + d1)
    (hc : c = g - a*s - t + d0)
    (hf : l^3 + a*l^2 + b*l + c = N*g) :
    (N-1-l^2/s)*g =
      l^3+a*l^2-l*p-a*l*t/s-a*s-t+l*d1+d0 := by
  rw [hb, hc] at hf
  linear_combination -hf

/-- Centering the corrected trace ledger. -/
theorem irregular_cubic_annihilator_center (N s a g t E : ℝ)
    (h : (N-s-1)*g = s*(s-1)*(s-1+a)-(a+1)*t+E) :
    (N-s-1)*(s-1+a-g) =
      (N-s^2-1)*(s-1+a)+(a+1)*t-E := by
  linear_combination -h

/-- A rank-zero primitive positive integral Perron vector is constant once its spread is less than one. -/
theorem cubic_annihilator_integer_spread (x y : ℤ)
    (h1 : x ≤ y) (h2 : (y : ℝ)-(x : ℝ) < 1) : x = y := by
  have h3 : (y-x : ℤ) < 1 := by exact_mod_cast h2
  omega

/-- The quarter-integer leave budgets are separated from the half-integer cubic budget. -/
theorem quadratic_annihilator_quarter_gap (j k e : ℤ) (alpha : ℝ)
    (he : e = 0 ∨ e = 1)
    (h1 : |alpha - ((j : ℝ)+(1+2*(e : ℝ))/4)| ≤ 1/16)
    (h2 : |alpha - ((k : ℝ)+1/2)| ≤ 1/16) : False := by
  have hn : 4*j-4*k+2*e-1 ≠ 0 := by rcases he with h | h <;> omega
  have hInt : (4*j-4*k+2*e-1 : ℤ) ≤ -1 ∨ 1 ≤ 4*j-4*k+2*e-1 := by omega
  have hL := (abs_le.mp h1).1
  have hU := (abs_le.mp h1).2
  have hL' := (abs_le.mp h2).1
  have hU' := (abs_le.mp h2).2
  rcases hInt with h | h
  · have hr : 4*(j : ℝ)-4*(k : ℝ)+2*(e : ℝ)-1 ≤ -1 := by exact_mod_cast h
    linarith
  · have hr : (1 : ℝ) ≤ 4*(j : ℝ)-4*(k : ℝ)+2*(e : ℝ)-1 := by exact_mod_cast h
    linarith

end Erdos552

#print axioms Erdos552.irregular_cubic_annihilator_trace
#print axioms Erdos552.irregular_cubic_annihilator_center
#print axioms Erdos552.cubic_annihilator_integer_spread
#print axioms Erdos552.quadratic_annihilator_quarter_gap
