import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace VegaC00Sharp
noncomputable def quadratic (a b c x : ℝ) := a+b*x+c*x*x

/-- The three Bernstein controls certify a quadratic on its full closed interval. -/
theorem nonnegative_on_interval (a b c l r t : ℝ) (hlt : l≤t) (htr : t≤r)
    (left : 0≤quadratic a b c l) (middle : 0≤2*a+b*(l+r)+2*c*l*r)
    (right : 0≤quadratic a b c r) : 0≤quadratic a b c t := by
  by_cases eq : r=l
  · have ht : t=l := by linarith
    simpa only [ht] using left
  have width : 0<(r-l)^2 := sq_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne (hlt.trans htr) (Ne.symm eq)))
  have ident : (r-l)^2*quadratic a b c t =
      (r-t)^2*quadratic a b c l+(r-t)*(t-l)*(2*a+b*(l+r)+2*c*l*r)
        +(t-l)^2*quadratic a b c r := by unfold quadratic; ring
  have hl : 0≤t-l := sub_nonneg.mpr hlt
  have hr : 0≤r-t := sub_nonneg.mpr htr
  have positive : 0≤(r-l)^2*quadratic a b c t := by rw [ident]; positivity
  exact nonneg_of_mul_nonneg_right positive width
end VegaC00Sharp
#print axioms VegaC00Sharp.nonnegative_on_interval
