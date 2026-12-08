import OddRegularHullSigns
import EvenRegularHullSigns

namespace Erdos132.RegularHullParameters
open Real

/-- For theta=pi/h, h≥7, the odd-order certificate may be applied at
t=cos(theta/2).  The angle form also covers the whole continuous interval. -/
theorem odd_cosine_range {x : ℝ} (pos : 0<x) (cap : x≤pi/14) :
    487/500 < cos x ∧ cos x < 1 := by
  have hp := Real.pi_pos
  have sx := Real.sin_lt (show 0 < x/2 by linarith only [pos])
  have nonneg : 0 ≤ sin (x/2) := (Real.sin_pos_of_pos_of_lt_pi
    (by linarith only [pos]) (by linarith only [hp,cap])).le
  have small : sin (x/2) ≤ 9/80 := by linarith only [sx,cap,Real.pi_lt_d2]
  have square_bound := mul_self_le_mul_self nonneg small
  have ident := Real.cos_two_mul (x/2)
  rw [show 2*(x/2) = x by ring] at ident
  have unit := Real.sin_sq_add_cos_sq (x/2)
  constructor
  · nlinarith only [ident,unit,square_bound]
  · have h := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by norm_num)
      (show x≤pi by linarith only [cap,hp]) pos
    simpa only [Real.cos_zero] using h

/-- The radial root R and the cosine a of the half-gap admit one rational
parameter. This supplies the physical input for all five even-order signs. -/
theorem even_radial_parameters {a R : ℝ} (lower : 6/7≤a) (upper : a<1)
    (rad : 0≤R) (curve : R^2+2*a*R+1=4*a^2) :
    ∃ w : ℝ, 0<w ∧ w<1/5 ∧ a=EvenRegularHullSigns.cosOne w ∧
      R=EvenRegularHullSigns.radius w := by
  have hx : 0 < 1-a := sub_pos.mpr upper
  have hxne := ne_of_gt hx
  have hi : R < (3*a-1)/2 := by
    by_contra! bad
    have hp := mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ R+(3*a-1)/2+2*a by linarith only [lower,rad])
    nlinarith only [hp,curve,sq_pos_of_pos hx]
  have lo : (8*a-3)/5 < R := by
    by_contra! bad
    have hp := mul_nonneg (sub_nonneg.mpr bad)
      (show 0 ≤ R+(8*a-3)/5+2*a by linarith only [lower,rad])
    have hq : (1-a)*(-(2/5:ℝ)+(44/25)*(1-a))<0 :=
      mul_neg_of_pos_of_neg hx (by linarith only [lower])
    nlinarith only [hp,hq,curve]
  let w := (3*a-2*R-1)/(1-a)
  have wl : 0<w := div_pos (by linarith only [hi]) hx
  have wr : w<1/5 := (div_lt_iff₀ hx).mpr (by linarith only [lo])
  have hd : 0 < EvenRegularHullSigns.denom w := by
    unfold EvenRegularHullSigns.denom
    positivity
  have eqzero : R^2+2*a*R+1-4*a^2=0 := sub_eq_zero.mpr curve
  refine ⟨w,wl,wr,?_,?_⟩
  · unfold EvenRegularHullSigns.cosOne
    apply (eq_div_iff (ne_of_gt hd)).mpr
    have iden : (1-a)^2*(a*EvenRegularHullSigns.denom w-(5+2*w+w^2)) =
        4*(a-1)*(R^2+2*a*R+1-4*a^2) := by
      dsimp only [EvenRegularHullSigns.denom,w]
      field_simp [hxne] <;> ring
    rw [eqzero, mul_zero] at iden
    exact sub_eq_zero.mp ((mul_eq_zero.mp iden).resolve_left (pow_ne_zero _ hxne))
  · unfold EvenRegularHullSigns.radius
    apply (eq_div_iff (ne_of_gt hd)).mpr
    have iden : (1-a)^2*(R*EvenRegularHullSigns.denom w-(5-2*w-3*w^2)) =
        4*(R-1)*(R^2+2*a*R+1-4*a^2) := by
      dsimp only [EvenRegularHullSigns.denom,w]
      field_simp [hxne] <;> ring
    rw [eqzero, mul_zero] at iden
    exact sub_eq_zero.mp ((mul_eq_zero.mp iden).resolve_left (pow_ne_zero _ hxne))

#print axioms odd_cosine_range
#print axioms even_radial_parameters
end Erdos132.RegularHullParameters
