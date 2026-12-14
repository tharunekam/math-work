import Mathlib

namespace Erdos552

theorem mixed_norm_weighted_square (x m r : ℝ) :
    (1-r)*(x-m)^2+r*(x-m-1)^2 =
      (x-m-r)^2+r*(1-r) := by ring

theorem mixed_norm_weighted_log (a b r y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hy : 0 < y) (hmix : y = (1-r)*a+r*b) :
    (1-r)*Real.log a+r*Real.log b ≤ Real.log y := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hy)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb hy)
  rw [Real.log_div ha.ne' hy.ne'] at h1
  rw [Real.log_div hb.ne' hy.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hr1)
  have h4 := mul_le_mul_of_nonneg_left h2 hr
  have heq : (1-r)*(a/y-1)+r*(b/y-1) = 0 := by
    calc
      _ = ((1-r)*a+r*b)/y-1 := by ring
      _ = 0 := by rw [← hmix, div_self hy.ne']; ring
  nlinarith only [h3,h4,heq]

theorem mixed_norm_scale (w c a : ℝ) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (ha : 1/2 ≤ a) (hwc : 0 < w+c) :
    Real.log (w+c) ≤ Real.log (a^2*w+c)+4*max 0 (1-a) := by
  have ha0 : 0 < a := by linarith
  have ha2 : 0 < a^2 := by positivity
  have hz : 0 < a^2*w+c := by
    by_cases hw0 : w = 0
    · rw [hw0] at hwc ⊢
      simpa using hwc
    · exact add_pos_of_pos_of_nonneg (mul_pos ha2 (lt_of_le_of_ne hw (Ne.symm hw0))) hc
  by_cases h : 1 ≤ a
  · have hsq : 1 ≤ a^2 := by nlinarith [mul_nonneg (show 0 ≤ a-1 by linarith) (show 0 ≤ a+1 by linarith)]
    have hle : w+c ≤ a^2*w+c := by nlinarith only [mul_nonneg (sub_nonneg.mpr hsq) hw]
    rw [max_eq_left (show 1-a ≤ 0 by linarith)]
    linarith only [(Real.log_le_log_iff hwc hz).2 hle]
  · have hlt : a < 1 := lt_of_not_ge h
    have hsq : a^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ a+1 by linarith)]
    have hle : a^2*(w+c) ≤ a^2*w+c := by nlinarith only [mul_nonneg (sub_nonneg.mpr hsq) hc]
    have hp : 0 < a^2*(w+c) := mul_pos ha2 hwc
    have hlog := (Real.log_le_log_iff hp hz).2 hle
    rw [Real.log_mul (pow_ne_zero _ ha0.ne') hwc.ne', Real.log_pow] at hlog
    norm_num at hlog
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr ha0)
    rw [Real.log_inv] at hi
    have hratio : (1:ℝ)/a ≤ 1+2*(1-a) :=
      (div_le_iff₀ ha0).2 (by nlinarith only [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 2*a-1 by linarith)])
    have hratio' : a⁻¹ ≤ 1+2*(1-a) := by simpa [one_div] using hratio
    rw [max_eq_right (show 0 ≤ 1-a by linarith)]
    linarith only [hlog,hi,hratio']

theorem mixed_norm_low_debit (y u : ℝ) (hy : 0 < y) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (hyu : y ≤ u^2) :
    Real.log y ≤ y-1-(1-u)^2 := by
  have hs := Real.sq_sqrt hy.le
  have hs0 := Real.sqrt_nonneg y
  have hsu : Real.sqrt y ≤ u := by
    by_contra! h
    nlinarith only [hs,hyu,mul_pos (sub_pos.mpr h)
      (show 0 < Real.sqrt y+u by linarith)]
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  rw [Real.log_sqrt hy.le] at hlog
  nlinarith only [hlog,hs,mul_nonneg (show 0 ≤ u-Real.sqrt y by linarith)
    (show 0 ≤ 2-u-Real.sqrt y by linarith)]

theorem mixed_norm_ledger (e n l c theta u err : ℝ)
    (h : 0 ≤ e/4+(c-3/4)*n-((1-theta)/4+(1-u)^2)*l+err) :
    (3-4*c)*n+(1-theta+4*(1-u)^2)*l ≤ e+4*err := by
  nlinarith only [h]

theorem mixed_norm_joint_cost (e i s c b : ℝ)
    (hs : 0 ≤ s) (hcb : c ≤ b) (h : c*i+b*s ≤ e) :
    c*(i+s) ≤ e := by
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr hcb) hs]

theorem mixed_norm_narrow_counts (t z e i l : ℝ)
    (ht : 9/20 ≤ t) (htu : t ≤ 6659/12500)
    (hz : |z| ≤ 9/250) (he : e ≤ 1125/164836)
    (hi : (477609/250000)*i ≤ 26/125)
    (hl : (59626/15625)*l ≤ 26/125) :
    1/3 ≤ t-e/(91/100)-i ∧
    1/3 ≤ 1-t-e/(21609/250000)-l ∧
    82/1000 ≤ (t+z)/2-e/(91/100)-i ∧
    82/1000 ≤ (t-z)/2-e/(91/100)-i ∧
    82/1000 ≤ (1-t-z)/2-e/(21609/250000)-l ∧
    82/1000 ≤ (1-t+z)/2-e/(21609/250000)-l := by
  have hz1 := (abs_le.mp hz).1
  have hz2 := (abs_le.mp hz).2
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem mixed_norm_wide_counts (t e i l : ℝ)
    (ht : 41/100 ≤ t) (htu : t ≤ 3567/6250)
    (he : e ≤ 2125/82418)
    (hi : (363089/250000)*i ≤ 21/100)
    (hl : (905411/250000)*l ≤ 21/100) :
    233/1000 ≤ t-e/(81/100)-i ∧
    233/1000 ≤ 1-t-e/(47089/250000)-l := by
  constructor <;> linarith

end Erdos552

#print axioms Erdos552.mixed_norm_weighted_square
#print axioms Erdos552.mixed_norm_weighted_log
#print axioms Erdos552.mixed_norm_scale
#print axioms Erdos552.mixed_norm_low_debit
#print axioms Erdos552.mixed_norm_ledger
#print axioms Erdos552.mixed_norm_joint_cost
#print axioms Erdos552.mixed_norm_narrow_counts
#print axioms Erdos552.mixed_norm_wide_counts
