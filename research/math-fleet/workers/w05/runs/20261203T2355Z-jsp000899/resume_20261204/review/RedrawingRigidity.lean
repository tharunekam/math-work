import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact algebra for the monochromatic four-site step in the doubled-angle
redrawing proof. This file does not formalize the full distance conjecture. -/

namespace RedrawingRigidity

noncomputable section

/-- Twice the numerator determining the circumcenter height through 0,1,z,
before division by the imaginary coordinate of z. -/
def heightNum (x y : ℝ) : ℝ := x^2 + y^2 - x

/-- Cleared imaginary part of (w_z-w_v) conj(z-v)^2 after the two normalized
anchor equations have given w_z=z^2 (x-1)/D_z and the analogous w_v. -/
def clearedBearing (x y u t : ℝ) : ℝ :=
  (2*x*y*(x-1)*heightNum u t - 2*u*t*(u-1)*heightNum x y) *
      ((x-u)^2-(y-t)^2) -
    ((x^2-y^2)*(x-1)*heightNum u t - (u^2-t^2)*(u-1)*heightNum x y) *
      (2*(x-u)*(y-t))

theorem fourSiteFactorization (x y u t : ℝ) :
    clearedBearing x y u t =
      2*(x*t-u*y)*((x-1)*t-(u-1)*y)*(t*heightNum x y-y*heightNum u t) := by
  unfold clearedBearing heightNum
  ring

/-- Under the two noncollinearity determinants and the normalized edge
bearing equation, the two candidate circumcenter heights agree after
cross multiplication. This is the algebraic four-site concyclicity step. -/
theorem fourSiteHeightAgreement (x y u t : ℝ)
    (atZero : x*t-u*y ≠ 0) (atOne : (x-1)*t-(u-1)*y ≠ 0)
    (edge : clearedBearing x y u t = 0) : t*heightNum x y = y*heightNum u t := by
  rw [fourSiteFactorization] at edge
  exact sub_eq_zero.mp ((mul_eq_zero.mp edge).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) atZero) atOne))

/-- Quartic identity valid in every commutative ring. In its geometric use,
Z and B are a complex site and its conjugate, and a is an anchor. -/
theorem circleQuarticFactorization {R : Type*} [CommRing R] (a Z B : R) :
    (Z^2-a^2)*(a*B-1)^2-(a^2*B^2-1)*(Z-a)^2 =
      2*(Z-a)*(a*B-1)*(a^2*B-Z) := by
  ring

#print axioms fourSiteFactorization
#print axioms fourSiteHeightAgreement
#print axioms circleQuarticFactorization

end
end RedrawingRigidity
