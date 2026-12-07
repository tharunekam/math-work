import Mathlib

namespace Erdos132.WeightedRarityArithmetic

/-- From a linear old-neighbor cost and a uniform row-coincidence bound,
the loss of old labels is linear in the ambient-to-marked size ratio. -/
theorem half_survival {j t u R old Z L C : ℝ} (jt : 1≤j) (tt : 1≤t)
    (uu : 0≤u) (rr : 0≤R) (cl : 0≤C) (ll : 0≤L) (constants : 11*L+3≤6*C)
    (spokes : j-1≤2*old) (loss : old≤R+2*L*u+L+1)
    (energy : j^2*(u+1)≤Z*(2*j+C*u))
    (freq : 2*R<j-1 → 2*Z≤j*(t+1)) :
    j-1≤2*R+4*C*t := by
  by_cases rich : j-1≤2*R
  · nlinarith only [rich,mul_nonneg cl (show 0≤t by linarith)]
  have z := freq (by linarith)
  have den : 0≤2*j+C*u := by positivity
  have scaled := mul_le_mul_of_nonneg_right z den
  have jd : j*(2*j*(u+1))≤j*((t+1)*(2*j+C*u)) := by
    nlinarith only [energy,scaled]
  have reduce : 2*j*(u+1)≤(t+1)*(2*j+C*u) := by
    by_contra! bad
    have p := mul_pos (show 0<j by linarith) (sub_pos.mpr bad)
    nlinarith only [p,jd]
  by_cases large : 2*C*(t+1)≤j
  · have product := mul_nonneg (sub_nonneg.mpr large) uu
    have factor : j*(3*u)≤j*(4*t) := by nlinarith only [reduce,product]
    have small : 3*u≤4*t := by
      by_contra! bad
      have p := mul_pos (show 0<j by linarith) (sub_pos.mpr bad)
      nlinarith only [p,factor]
    have weighted := mul_le_mul_of_nonneg_left small ll
    have more := mul_nonneg (show 0≤L+1 by linarith) (show 0≤t-1 by linarith)
    have c := mul_le_mul_of_nonneg_right constants (show 0≤t by linarith)
    nlinarith only [spokes,loss,weighted,more,c]
  · have mono := mul_nonneg cl (show 0≤t-1 by linarith)
    nlinarith only [large,mono,rr]

#print axioms half_survival

end Erdos132.WeightedRarityArithmetic