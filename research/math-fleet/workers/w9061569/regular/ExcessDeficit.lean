import Mathlib

namespace Erdos552

/-- Row budget when all leave neighbours of a deficient vertex are deficient. -/
theorem excess_deficit_row_budget (D m F j s l E : ℝ)
    (hj : 0 ≤ j) (hs : s ≤ D)
    (hl : (D-1)*j-m ≤ l)
    (hE : E ≤ F-j-(m-j)*s-l) :
    E ≤ F-m*D+m+m*(D-s) := by
  have hp : 0 ≤ j*(D-s) := mul_nonneg hj (sub_nonneg.mpr hs)
  nlinarith only [hl, hE, hp]

/-- Each good vertex of deficit at least two pays the uniform excess budget. -/
theorem excess_deficit_good_payment (D m j l : ℝ)
    (hD : 1 ≤ D) (hj : 2 ≤ j)
    (hl : (D-1)*j-m ≤ l) :
    (2*(D-1)-m)*(j-1) ≤ (j-1)*l := by
  have hp : 0 ≤ (D-1)*(j-2) :=
    mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hj)
  have hgap : 2*(D-1)-m ≤ l := by nlinarith only [hp, hl]
  have hj' : 0 ≤ j-1 := by linarith
  calc
    (2*(D-1)-m)*(j-1) ≤ l*(j-1) := mul_le_mul_of_nonneg_right hgap hj'
    _ = (j-1)*l := mul_comm _ _

/-- Eliminating the number of exceptional vertices from the summed budget. -/
theorem excess_deficit_global_budget (D C h e c Z U : ℝ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hh : 1 ≤ h)
    (hc : D*c ≤ Z) (he : C*(e-(h-1)*c) ≤ U) :
    D*C*e ≤ D*U+C*(h-1)*Z := by
  have h1 := mul_le_mul_of_nonneg_left he hD
  have h2 := mul_le_mul_of_nonneg_left hc
    (mul_nonneg hC (sub_nonneg.mpr hh))
  nlinarith only [h1, h2]

end Erdos552

#print axioms Erdos552.excess_deficit_row_budget
#print axioms Erdos552.excess_deficit_good_payment
#print axioms Erdos552.excess_deficit_global_budget
