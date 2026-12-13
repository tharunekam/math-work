import Mathlib

namespace Erdos552

theorem trace_window_cross (p x rho high cross e f : ℝ)
    (hh : p * (1 / 2 + x) - e ≤ high)
    (hc : p * (1 - p) - f ≤ cross)
    (hcap : cross ≤ rho - 2 * high + p) :
    p * (1 + 2 * x - p) - 2 * e - f ≤ rho := by
  linarith

theorem trace_window_chord (p x b : ℝ)
    (hp0 : 0 ≤ p) (hp : p ≤ 1) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hpx : x - b ≤ p) :
    x * (1 + x) - b * (1 + x) ≤ p * (1 + 2 * x - p) := by
  by_cases h : x ≤ p
  · have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + x - p by linarith)
    have h2 := mul_nonneg hb (show 0 ≤ 1 + x by linarith)
    nlinarith
  · have h1 := mul_nonneg (show 0 ≤ p - x + b by linarith)
        (show 0 ≤ 1 + x - p by linarith)
    have h2 := mul_nonneg hb hp0
    nlinarith

theorem trace_window_gap (x rho : ℝ)
    (h : x + x^2 ≤ rho) :
    1 / 4 ≤ 1 / 2 - 2*x + rho := by
  nlinarith [sq_nonneg (x - 1/2)]

theorem trace_window_finite (x rho err : ℝ)
    (he : 0 ≤ err) (hr : 0 ≤ rho)
    (h : 0 ≤ x → x + x^2 - err ≤ rho) :
    1 / 4 - err ≤ 1 / 2 - 2*x + rho := by
  by_cases hx : 0 ≤ x
  · nlinarith [h hx, sq_nonneg (x - 1/2)]
  · linarith

theorem trace_window_good (g mu : ℝ)
    (h : 0 ≤ g * (mu - g)) : g^2 - mu*g ≤ 0 := by
  nlinarith

theorem trace_window_enlarged (t : ℝ)
    (hl : -(6/5 : ℝ) ≤ t) (hu : t ≤ 1/5) :
    t^2 + t ≤ 6/25 := by
  nlinarith [mul_nonneg (show 0 ≤ t + 6/5 by linarith)
    (show 0 ≤ 1/5 - t by linarith)]

theorem trace_window_exception_budget (good bad : ℝ)
    (hgood : good ≤ 6/25) (htotal : 1/4 ≤ good + bad) :
    1/100 ≤ bad := by
  linarith

theorem trace_window_equality (x p rho : ℝ)
    (hx : 0 ≤ x) (hp : p ≤ 1) (hpx : x ≤ p)
    (hr : p * (1 + 2*x - p) ≤ rho)
    (he : 1/2 - 2*x + rho = 1/4) :
    x = 1/2 ∧ p = 1/2 ∧ rho = 3/4 := by
  have hprod := mul_nonneg (sub_nonneg.mpr hpx)
    (show 0 ≤ 1 + x - p by linarith)
  have hsq : (x - 1/2)^2 ≤ 0 := by nlinarith
  have hx0 : x = 1/2 := by nlinarith [sq_nonneg (x - 1/2)]
  subst x
  have haux := mul_nonneg (show 0 ≤ p - 1/2 by linarith)
    (show 0 ≤ 1 - p by linarith)
  have hp0 : p = 1/2 := by nlinarith
  exact ⟨rfl, hp0, by linarith⟩

end Erdos552

#print axioms Erdos552.trace_window_cross
#print axioms Erdos552.trace_window_chord
#print axioms Erdos552.trace_window_gap
#print axioms Erdos552.trace_window_finite
#print axioms Erdos552.trace_window_good
#print axioms Erdos552.trace_window_enlarged
#print axioms Erdos552.trace_window_exception_budget
#print axioms Erdos552.trace_window_equality
