import Mathlib

namespace Erdos552

theorem square_band_polynomial (d a b u e r : ℝ) :
    let m := a+b
    let z := e+(d-1)*(b-1)+u*(d+b)-r
    let t := d-1-a*b-(2*d-1+b-a)*u+r
    let v := (d+b-1)*(b-u)^2+(d-a-1)*(b-u)*(a+u)
             -m*(a+u)*t+2*m*(a+u)*e
    let X := d*((2*b-1)*(a-1)+(b-1)+2*b*u)
              +(a-1)*b*(b-1)+(b^2-1)*u
    (b-u)*(z^2-v)+(a+u)*(z+m*(b-u))^2 =
      m*(z^2+(b-u)*((1-r)*(a+u)+X)) := by
  dsimp
  ring

theorem square_band_extra_nonneg (d a b u : ℝ)
    (hd : 0 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 0 ≤ u) :
    0 ≤ d*((2*b-1)*(a-1)+(b-1)+2*b*u)
          +(a-1)*b*(b-1)+(b^2-1)*u := by
  have ha' : 0 ≤ a-1 := sub_nonneg.mpr ha
  have hb' : 0 ≤ b-1 := sub_nonneg.mpr hb
  have hb0 : 0 ≤ b := by linarith
  have ht : 0 ≤ 2*b-1 := by linarith
  have hb2 : 0 ≤ b^2-1 := by
    nlinarith [mul_nonneg hb' (show 0 ≤ b+1 by linarith)]
  positivity

theorem square_band_radius (a b u z X delta r : ℝ)
    (ha : 0 < a+u) (hb : 0 < b-u) (hX : 0 ≤ X) (hdelta : 0 ≤ delta)
    (h : (r-1)*(a+u)*(b-u)=z^2+(b-u)*X+delta) :
    1 ≤ r := by
  by_contra! hr
  have hn : (r-1)*(a+u)*(b-u) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hr) ha) hb
  have hp : 0 ≤ z^2+(b-u)*X+delta := by positivity
  linarith

theorem square_band_zero_defects (b u z X delta : ℝ)
    (hb : 0 < b-u) (hX : 0 ≤ X) (hdelta : 0 ≤ delta)
    (h : 0 = z^2+(b-u)*X+delta) :
    z=0 ∧ X=0 ∧ delta=0 := by
  have hprod : 0 ≤ (b-u)*X := mul_nonneg (le_of_lt hb) hX
  have hs : z^2=0 := by nlinarith [sq_nonneg z]
  have hx : (b-u)*X=0 := by nlinarith [sq_nonneg z]
  have he : delta=0 := by nlinarith [sq_nonneg z]
  exact ⟨by nlinarith, (mul_eq_zero.mp hx).resolve_left (ne_of_gt hb), he⟩

theorem square_band_extra_zero (d a b u : ℝ)
    (hd : 0 < d) (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 0 ≤ u)
    (h : d*((2*b-1)*(a-1)+(b-1)+2*b*u)
          +(a-1)*b*(b-1)+(b^2-1)*u=0) :
    a=1 ∧ b=1 ∧ u=0 := by
  have ha' : 0 ≤ a-1 := sub_nonneg.mpr ha
  have hb' : 0 ≤ b-1 := sub_nonneg.mpr hb
  have hb0 : 0 ≤ b := by linarith
  have ht : 0 < 2*b-1 := by linarith
  have hb2 : 0 ≤ b^2-1 := by
    nlinarith [mul_nonneg hb' (show 0 ≤ b+1 by linarith)]
  have hA : 0 ≤ (2*b-1)*(a-1) := mul_nonneg (le_of_lt ht) ha'
  have hB : 0 ≤ 2*b*u := by positivity
  have hcore : 0 ≤ (2*b-1)*(a-1)+(b-1)+2*b*u := by positivity
  have hprod : 0 ≤ d*((2*b-1)*(a-1)+(b-1)+2*b*u) := by positivity
  have hC : 0 ≤ (a-1)*b*(b-1) := by positivity
  have hD : 0 ≤ (b^2-1)*u := by positivity
  have hcoreProd : d*((2*b-1)*(a-1)+(b-1)+2*b*u)=0 := by linarith
  have hcore0 := (mul_eq_zero.mp hcoreProd).resolve_left (ne_of_gt hd)
  have hA0 : (2*b-1)*(a-1)=0 := by linarith
  have ha0 : a-1=0 := (mul_eq_zero.mp hA0).resolve_left (ne_of_gt ht)
  have hbEq : b=1 := by linarith
  have hB0 : 2*b*u=0 := by linarith
  have hu0 := (mul_eq_zero.mp hB0).resolve_left (show 2*b ≠ 0 by positivity)
  exact ⟨by linarith, hbEq, hu0⟩

theorem square_band_large_gap (d a b u : ℝ)
    (hd : 0 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 0 ≤ u)
    (hub : u ≤ b) (hm : 3 ≤ a+b) :
    d*(a+u) ≤ 3*(d*((2*b-1)*(a-1)+(b-1)+2*b*u)
          +(a-1)*b*(b-1)+(b^2-1)*u) := by
  have ha' : 0 ≤ a-1 := sub_nonneg.mpr ha
  have hb' : 0 ≤ b-1 := sub_nonneg.mpr hb
  have hb0 : 0 ≤ b := by linarith
  have hP := mul_nonneg (show 0 ≤ 2*b-2 by linarith) ha'
  have hQ : 0 ≤ 2*b*u := by positivity
  have hb2 : 0 ≤ b^2-1 := by
    nlinarith [mul_nonneg hb' (show 0 ≤ b+1 by linarith)]
  have hC : 0 ≤ (a-1)*b*(b-1) := by positivity
  have hE : 0 ≤ (b^2-1)*u := by positivity
  have hcore : 0 ≤ 3*((2*b-1)*(a-1)+(b-1)+2*b*u)-(a+u) := by
    nlinarith
  nlinarith [mul_nonneg hd hcore]

theorem square_band_even_parity_boundary (d u delta : ℝ)
    (hd : 2 < d) (hu : 0 ≤ u) (hdelta : 0 ≤ delta)
    (hmean : (2*d-1)*u ≤ 1)
    (h : 0=u*(2*d-2-(d^2+2)*u)+delta) :
    u=0 ∧ delta=0 := by
  have hp : 0 < 2*d-1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hmean (show 0 ≤ d^2+2 by positivity)
  have hstrict : d^2+2 < (2*d-1)*(2*d-2) := by
    nlinarith [mul_pos (show 0 < d by linarith) (show 0 < d-2 by linarith)]
  have hpos : 0 < 2*d-2-(d^2+2)*u := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) hn
    nlinarith
  have hu0 : u=0 := by
    by_contra hn
    have hpositive := mul_pos (lt_of_le_of_ne hu (Ne.symm hn)) hpos
    linarith
  exact ⟨hu0, by simp [hu0] at h; linarith⟩

end Erdos552

#print axioms Erdos552.square_band_polynomial
#print axioms Erdos552.square_band_extra_nonneg
#print axioms Erdos552.square_band_radius
#print axioms Erdos552.square_band_zero_defects
#print axioms Erdos552.square_band_extra_zero
#print axioms Erdos552.square_band_large_gap
#print axioms Erdos552.square_band_even_parity_boundary
