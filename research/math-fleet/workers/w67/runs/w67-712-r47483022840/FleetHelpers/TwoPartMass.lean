import Mathlib

namespace FleetHelpers.TwoPartMass

theorem combine_resource (J W a z D C : ℝ)
    (hW : 0 ≤ W) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hrow : J^2 ≤ W*a*(D-C)) (hvariance : D^2 ≤ z*C) :
    z*J^2 ≤ W*a*(z*D-D^2) := by
  have h₁ := mul_le_mul_of_nonneg_left hrow hz
  have h₂ := mul_le_mul_of_nonneg_left hvariance (mul_nonneg hW ha)
  nlinarith only [h₁,h₂]

theorem resource_young (J W C b : ℝ) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hb : 0 < b) (hj : J^2 ≤ C*W) :
    b*(6*J-b*W) ≤ 9*C := by
  by_cases hc : C = 0
  · rw [hc,zero_mul] at hj
    have hJ : J = 0 := by
      by_contra hne
      by_cases hn : 0 ≤ J
      · have hp : 0 < J := lt_of_le_of_ne hn (Ne.symm hne)
        nlinarith only [hj,mul_pos hp hp]
      · have hp : 0 < -J := by linarith
        nlinarith only [hj,mul_pos hp hp]
    rw [hc,hJ]
    nlinarith only [mul_nonneg (sq_nonneg b) hW]
  · have hp : 0 < C := lt_of_le_of_ne hC (Ne.symm hc)
    by_contra! h
    have hbad := mul_pos hp (sub_pos.mpr h)
    have hslack := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hj)
    nlinarith only [hbad,hslack,sq_nonneg (3*C-b*J)]

theorem endpoint_gap (d t : ℝ) (hd : 0 ≤ d) (ht : t ≤ 1) :
    1+t+11*d/8-15*d^2/8 < (17/12-d/4+t/4)^2 := by
  have hcoef : 0 ≤ 1-((17/12-d/4+t/4)+(5/3-d/4))/4 := by linarith
  have hmove := mul_nonneg (sub_nonneg.mpr ht) hcoef
  have hident : (5/3-d/4)^2-(2+11*d/8-15*d^2/8) =
      (31/16)*(d-53/93)^2+221/1488 := by ring
  nlinarith only [hmove,hident,sq_nonneg (d-53/93)]

theorem scale_first_moment (Z c : ℝ) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1/2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 2) :
    2*Z*(2-c/2)^2 ≤ (2-c*Z)^2 := by
  have hcSq : c^2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc1) (add_nonneg (by norm_num : (0:ℝ) ≤ 2) hc0)]
  have hprod := mul_le_mul_of_nonneg_right hcSq hZ0
  have hc : 0 ≤ 8-c^2*Z := by linarith
  have h := mul_nonneg (sub_nonneg.mpr hZ1) hc
  nlinarith only [h]

theorem normalized_contradiction (Z d t : ℝ) (hZ0 : 0 < Z) (hZ1 : Z ≤ 1/2)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 2/3) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Z*(2+2*t+11*d/4-15*d^2/4) < (2-Z*(7/6+d/2-t/2))^2 := by
  let c : ℝ := 7/6+d/2-t/2
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c ≤ 2 := by dsimp [c]; linarith
  have hs := scale_first_moment Z c hZ0.le hZ1 hc0 hc1
  have he := endpoint_gap d t hd0 ht1
  have he' : 2+2*t+11*d/4-15*d^2/4 < 2*(2-c/2)^2 := by
    dsimp [c]
    nlinarith only [he]
  have ht := mul_lt_mul_of_pos_left he' hZ0
  change Z*(2+2*t+11*d/4-15*d^2/4) < (2-Z*c)^2
  nlinarith only [ht,hs]

theorem mass_two_scalar_contradiction (Z D T : ℝ)
    (hZ0 : 0 < Z) (hZ1 : Z ≤ 1/2) (hD0 : 0 ≤ D) (hD1 : 3*D ≤ 2*Z)
    (hT0 : 0 ≤ T) (hT1 : T ≤ Z) :
    2*Z+2*T+11*D/4-15*D^2/(4*Z) < (2-7*Z/6-D/2+T/2)^2 := by
  have hd : D/Z ≤ 2/3 := by apply (div_le_iff₀ hZ0).2; linarith
  have ht : T/Z ≤ 1 := by apply (div_le_iff₀ hZ0).2; simpa using hT1
  have h := normalized_contradiction Z (D/Z) (T/Z) hZ0 hZ1
    (div_nonneg hD0 hZ0.le) hd (div_nonneg hT0 hZ0.le) ht
  convert h using 1 <;> field_simp [hZ0.ne'] <;> ring

end FleetHelpers.TwoPartMass
