import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FleetHelpers.WeakBipartiteScalar

/-- The two six-vertex inequalities close the full density optimization over
both class masses. The first class is chosen to be the larger one. -/
theorem bound (a b x y : ℝ) (an : 0≤a) (bn : 0≤b) (ba : b≤a) (unit : a+b=1)
    (xh : x≤1) (one : 9*(x+y)≤13) (two : 9*(2*x+y)≤21) :
    3*a*b*(a*x+b*y)≤400/729 := by
  have bi : b=1-a := by linarith only [unit]
  by_cases middle : a≤2*b
  · have h1 := mul_le_mul_of_nonneg_left one (sub_nonneg.mpr middle)
    have h2 := mul_le_mul_of_nonneg_left two (sub_nonneg.mpr ba)
    have mixed : 9*(a*x+b*y)≤8*a+5*b := by linarith only [h1,h2]
    have scaled := mul_le_mul_of_nonneg_left mixed (mul_nonneg an bn)
    have square := mul_nonneg (sq_nonneg (a-5/9)) (show 0≤a+16/9 by linarith only [an])
    rw [bi] at scaled ⊢
    linarith only [scaled,square]
  · have h1 := mul_le_mul_of_nonneg_left xh (show 0≤a-2*b by linarith only [lt_of_not_ge middle])
    have h2 := mul_le_mul_of_nonneg_left two bn
    have mixed : 3*(a*x+b*y)≤3*a+b := by linarith only [h1,h2]
    have scaled := mul_le_mul_of_nonneg_left mixed (mul_nonneg an bn)
    have big : 2/3≤a := by linarith only [unit,lt_of_not_ge middle]
    have co : 0≤2*a^2+a/3-7/9 := by
      nlinarith only [big,mul_nonneg (sub_nonneg.mpr big) (show 0≤a+2/3 by linarith only [an])]
    have pos := mul_nonneg (sub_nonneg.mpr big) co
    rw [bi] at scaled ⊢
    linarith only [scaled,pos]

end FleetHelpers.WeakBipartiteScalar
