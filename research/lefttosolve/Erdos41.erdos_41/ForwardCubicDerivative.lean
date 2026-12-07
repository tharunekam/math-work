module
prelude
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos41.ForwardCubicDerivative

/-- Uniform cubic envelopes at a single pair of endpoints give a lower bound on the
discrete first difference. All scales and bounds are real, with integral instantiations allowed. -/
theorem lower (c e L a R g h : ℝ) (cp : 0<c) (ep : 0≤e) (Rp : 0<R)
    (Ra : R≤a) (aL : a≤L*R) (margin : 5*e*L≤c) (g0 : 0≤g) (gh : g≤h)
    (before : g^3≤(c+e)*a^2) (after : (c-e)*(a+R)^2≤h^3)
    (cap : h^3≤2*c*(a+R)^2) : c*R^3≤1728*a*(h-g)^3 := by
  have ap : 0<a := Rp.trans_le Ra
  have h0 := g0.trans gh
  have d0 : 0≤h-g := sub_nonneg.mpr gh
  have xupper : (a+R)^2≤4*a^2 := by
    have bound : a+R≤2*a := by linarith
    calc
      _ ≤ (2*a)^2 := pow_le_pow_left₀ (by positivity : 0≤a+R) bound 2
      _ = _ := by ring
  have lost : e*((a+R)^2+a^2) ≤ c*a*R := calc
    _ ≤ e*(5*a^2) := mul_le_mul_of_nonneg_left (by linarith) ep
    _ = (5*e*a)*a := by ring
    _ ≤ (5*e*(L*R))*a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aL (by positivity)) ap.le
    _ = (5*e*L)*(a*R) := by ring
    _ ≤ c*(a*R) := mul_le_mul_of_nonneg_right margin (by positivity)
    _ = _ := by ring
  have increase : c*a*R≤h^3-g^3 := by nlinarith [mul_nonneg cp.le (sq_nonneg R)]
  have factors : h^2+h*g+g^2≤3*h^2 := by
    nlinarith [mul_nonneg h0 d0,mul_nonneg g0 d0]
  have rhs := mul_le_mul_of_nonneg_right factors d0
  have low : c*a*R≤3*h^2*(h-g) := by nlinarith only [increase,rhs]
  have above : h^3≤8*c*a^2 := by
    have hh := mul_le_mul_of_nonneg_left xupper (show 0≤2*c by positivity)
    linarith
  have cubic := pow_le_pow_left₀ (by positivity : 0≤c*a*R) low 3
  have sq := pow_le_pow_left₀ (pow_nonneg h0 3) above 2
  have main : (c^2*a^3)*(c*R^3)≤(c^2*a^3)*(1728*a*(h-g)^3) := calc
    _ = (c*a*R)^3 := by ring
    _ ≤ (3*h^2*(h-g))^3 := cubic
    _ = 27*(h^3)^2*(h-g)^3 := by ring
    _ ≤ 27*(8*c*a^2)^2*(h-g)^3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left sq (by norm_num)) (pow_nonneg d0 3)
    _ = _ := by ring
  by_contra! bad
  exact (not_lt_of_ge main) (mul_lt_mul_of_pos_left bad (by positivity))

end Erdos41.ForwardCubicDerivative
#print axioms Erdos41.ForwardCubicDerivative.lower
