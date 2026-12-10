import Mathlib

namespace Erdos552

theorem square_hub_no_cross (a b : Bool) (hcomm : a = b)
    (hfour : ¬ (a = true ∧ b = true)) : a = false := by
  cases a <;> cases b <;> simp_all

theorem square_hub_positive_excess (y : ℤ) (hy : 1 ≤ y) :
    2*(y-1) ≤ y*(y-1) := by
  by_cases h : y = 1
  · simp [h]
  · have hp := mul_nonneg (show 0 ≤ y-2 by omega) (show 0 ≤ y-1 by omega)
    nlinarith only [hp]

theorem square_hub_bad_high (y : ℤ) (hy : y ≤ -2) :
    4 ≤ y*(y-1)-2 := by
  have hp := mul_nonneg (show 0 ≤ -y-2 by omega) (show 0 ≤ 3-y by omega)
  nlinarith only [hp]

theorem square_hub_small_middle_contradiction (D W : ℤ)
    (hD : 600 ≤ D) (hL : D^2-28*D ≤ W)
    (hU : W^2 ≤ 540*D^3) : False := by
  have h0 := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ D-28 by omega)
  have h1 := mul_nonneg (show 0 ≤ W-(D^2-28*D) by linarith)
    (show 0 ≤ W+(D^2-28*D) by nlinarith only [h0,hL])
  have h2 := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ D-596 by omega)
  have h3 : 0 < D^2 := by positivity
  have h4 := mul_pos h3 (show 0 < D*(D-596)+784 by linarith)
  nlinarith only [h1,h4,hU]

theorem square_hub_growing_middle_contradiction (D b W : ℤ)
    (hD : 0 < D) (hsize : 4*b^2 ≤ D) (hstrict : 24*b^3 < D)
    (hL : D^2-2*b^2*D ≤ W) (hU : W^2 ≤ 6*b^3*D^3) : False := by
  have h1 := mul_nonneg (le_of_lt hD) (show 0 ≤ D-4*b^2 by linarith)
  have h2 : D^2 ≤ 2*W := by nlinarith only [h1,hL]
  have h3 := mul_nonneg (show 0 ≤ 2*W-D^2 by linarith)
    (show 0 ≤ 2*W+D^2 by nlinarith only [h2,sq_nonneg D])
  have h4 : 0 < D^3 := by positivity
  have h5 := mul_pos h4 (show 0 < D-24*b^3 by linarith)
  nlinarith only [h3,h5,hU]

end Erdos552

#print axioms Erdos552.square_hub_no_cross
#print axioms Erdos552.square_hub_positive_excess
#print axioms Erdos552.square_hub_bad_high
#print axioms Erdos552.square_hub_small_middle_contradiction
#print axioms Erdos552.square_hub_growing_middle_contradiction
