module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public section

namespace Erdos132.DiameterArc

/-- A point strictly between two others in horizontal coordinate on an upper
semicircle is strictly closer to a nonzero upper-half-plane pin than one of the ends. -/
theorem middle_not_farthest (a u b v c w p q : ℝ)
    (hab : a < b) (hbc : b < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (q0 : 0 ≤ q) (pin : p ≠ 0 ∨ q ≠ 0)
    (rab : a^2 + u^2 = b^2 + v^2) (rcb : c^2 + w^2 = b^2 + v^2) :
    (b-p)^2 + (v-q)^2 < (a-p)^2 + (u-q)^2 ∨
    (b-p)^2 + (v-q)^2 < (c-p)^2 + (w-q)^2 := by
  by_cases hq : q = 0
  · subst q
    have hp := pin.resolve_right (by simp)
    rcases lt_or_gt_of_ne hp with hp | hp
    · right
      nlinarith [mul_pos (sub_pos.mpr hbc) (neg_pos.mpr hp)]
    · left
      nlinarith [mul_pos (sub_pos.mpr hab) hp]
  have qpos := q0.lt_of_ne' hq
  let t := (b-a)/(c-a)
  have hca : 0 < c-a := by linarith
  have tpos : 0 < t := div_pos (sub_pos.mpr hab) hca
  have tlt : t < 1 := (div_lt_one hca).mpr (by linarith)
  have mixX : (1-t)*a+t*c=b := by
    dsimp [t]
    field_simp
    ring
  let mid := (1-t)*u+t*w
  have mid0 : 0 ≤ mid := add_nonneg (mul_nonneg (by linarith) hu) (mul_nonneg tpos.le hw)
  have ssq : 0 < (a-c)^2 + (u-w)^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by linarith)) (sq_nonneg _)
  have correction := mul_pos (mul_pos tpos (sub_pos.mpr tlt)) ssq
  have id : ((1-t)*a+t*c)^2+mid^2 + t*(1-t)*((a-c)^2+(u-w)^2) =
      (1-t)*(a^2+u^2)+t*(c^2+w^2) := by dsimp [mid]; ring
  rw [mixX,rab,rcb] at id
  have vm : mid < v := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg mid0 hv)]
  have higher := mul_pos (sub_pos.mpr vm) qpos
  by_contra! hh
  have left : b*p+v*q ≤ a*p+u*q := by nlinarith only [hh.1,rab]
  have right : b*p+v*q ≤ c*p+w*q := by nlinarith only [hh.2,rcb]
  have h1 := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr tlt.le)
  have h2 := mul_le_mul_of_nonneg_left right tpos.le
  dsimp [mid] at higher
  nlinarith only [h1,h2,congrArg (fun x : ℝ => x*p) mixX,higher]

#print axioms middle_not_farthest
end Erdos132.DiameterArc
