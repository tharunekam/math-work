import Mathlib

namespace FleetHelpers.PairCoverBalance

theorem uncovered_rectangle (x y u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hux : u ≤ x) (hvy : v ≤ y) (hbudget : 8*(u+v) ≤ 3*(x+y)) :
    (x+y+|x-y|)*max (x+y-4*|x-y|) 0 ≤ 16*((x-u)*(y-v)) := by
  have hx := hu.trans hux
  have hy := hv.trans hvy
  have hpos := mul_nonneg (sub_nonneg.mpr hux) (sub_nonneg.mpr hvy)
  by_cases hcut : x+y-4*|x-y| ≤ 0
  · rw [max_eq_right hcut]
    nlinarith only [hpos]
  · rw [max_eq_left (le_of_not_ge hcut)]
    rcases le_total y x with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      have h := mul_le_mul_of_nonneg_left hbudget hx
      nlinarith only [h, mul_nonneg hu (sub_nonneg.mpr hxy), mul_nonneg hu hv]
    · rw [abs_of_nonpos (sub_nonpos.mpr hyx)]
      have h := mul_le_mul_of_nonneg_left hbudget hy
      nlinarith only [h, mul_nonneg hv (sub_nonneg.mpr hyx), mul_nonneg hu hv]

theorem zero_uncovered (s d : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h : (s+d)*max (s-4*d) 0 ≤ 0) : s ≤ 4*d := by
  by_contra! hbad
  have hpos : 0 < s-4*d := by linarith only [hbad]
  have hsd : 0 < s+d := by linarith only [hbad,hd]
  rw [max_eq_left hpos.le] at h
  exact (not_lt_of_ge h) (mul_pos hsd hpos)

theorem equal_degree_twins (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (heq : x-y = 0) (h : x+y ≤ 4*|x-y|) : x=0 ∧ y=0 := by
  rw [heq,abs_zero] at h
  constructor <;> linarith only [hx,hy,h]

theorem domination_spread (n A allResidual ri rj overlap s : ℝ)
    (hcover : overlap ≤ n-allResidual-A)
    (hall : ri+rj ≤ allResidual) (hspread : s = 2-ri-rj-2*overlap) :
    2*A-2*n+2+ri+rj ≤ s := by linarith only [hcover,hall,hspread]

theorem pair_score_monotone (a b d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hab : a ≤ b) :
    (a+d)*max (a-4*d) 0 ≤ (b+d)*max (b-4*d) 0 := by
  have hscale : a+d ≤ b+d := by linarith only [hab]
  have hcut : max (a-4*d) 0 ≤ max (b-4*d) 0 :=
    max_le_max_right 0 (sub_le_sub_right hab (4*d))
  exact mul_le_mul hscale hcut (le_max_right _ _) (add_nonneg (ha.trans hab) hd)

end FleetHelpers.PairCoverBalance
