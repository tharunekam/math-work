import TorsionDensityBudget

namespace Erdos132.TorsionDensityBudget

theorem all_order_survival {j t g R old Z : ℝ} (jt : 1≤j) (tt : 1≤t)
    (gg : 1≤g) (rr : 0≤R) (spokes : j-1≤2*old)
    (angles : old≤R+1+22*(g-1)^2+44*(g-1))
    (energy : j^2*g≤Z*(2*j+44*(g-1))) (freq : 2*R<j-1 → 2*Z≤j*(t+1)) :
    j-1≤2*R+200*t^2 := by
  by_cases rich : j-1≤2*R
  · nlinarith [sq_nonneg t]
  have z := freq (by linarith)
  have t0 : 0≤t := by linarith
  have bigden : 0≤2*j+44*(g-1) := by linarith
  have scaled := mul_le_mul_of_nonneg_right z bigden
  have jd : j*(j*g)≤j*((t+1)*(j+22*(g-1))) := by nlinarith
  have reduce : j*g≤(t+1)*(j+22*(g-1)) := by
    by_contra! bad
    have p := mul_pos (by linarith : 0<j) (sub_pos.mpr bad)
    nlinarith
  by_cases large : 88*(t+1)≤j
  · have product := mul_nonneg (by linarith : 0≤j-88*(t+1)) (by linarith : 0≤g-1)
    have factor : j*(3*(g-1))≤j*(4*t) := by nlinarith
    have small : 3*(g-1)≤4*t := by
      by_contra! bad
      have p := mul_pos (by linarith : 0<j) (sub_pos.mpr bad)
      nlinarith
    have low := mul_nonneg (by linarith : 0≤4*t-3*(g-1)) (by linarith : 0≤4*t+3*(g-1))
    nlinarith [mul_nonneg t0 (by linarith : 0≤t-1),sq_nonneg (g-1)]
  · nlinarith [mul_nonneg t0 (by linarith : 0≤t-1)]


-- The exact threshold criterion uses only natural arithmetic after the two
-- geometric bounds have been discharged.
theorem hundred_one {D R g : ℕ} (g1 : 1≤g)
    (bank : 50≤R+(g-1)*(4*g+2)) (freq : D<R+359/2)
    (energy : (101:ℕ)^2*g≤(D+1)*(2*101+8*(g-1))) : 2≤R := by
  apply tested_threshold (j:=101) (n:=359) (m:=50) (D:=D) (g:=g) (target:=4)
    (by decide) g1 (by decide) _ bank freq energy (by decide)
  intro k k1 bound
  by_contra! h
  interval_cases k <;> norm_num at *

theorem thousand_nine {D R g : ℕ} (g1 : 1≤g)
    (bank : 504≤R+(g-1)*(4*g+2)) (freq : D<R+11601/2)
    (energy : (1009:ℕ)^2*g≤(D+1)*(2*1009+8*(g-1))) : 2≤R := by
  apply tested_threshold (j:=1009) (n:=11601) (m:=504) (D:=D) (g:=g) (target:=12)
    (by decide) g1 (by decide) _ bank freq energy (by decide)
  intro k k1 bound
  by_contra! h
  interval_cases k <;> norm_num at *

#print axioms all_order_survival
#print axioms hundred_one
#print axioms thousand_nine

end Erdos132.TorsionDensityBudget
