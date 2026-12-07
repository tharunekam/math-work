import Mathlib

namespace FleetHelpers.MaximumRowDeletion

theorem retained_deficit {s a : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) (has : a ≤ s) :
    s*max (1-s+a) 0 ≤ a := by
  by_cases h : 0 ≤ 1-s+a
  · rw [max_eq_left h]
    nlinarith only [mul_nonneg (show 0 ≤ s-1 by linarith) (sub_nonneg.mpr has)]
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h))]
    simpa using ha

theorem residual_square_shift {h r d : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hd : h-r ≤ d) : h^2-r^2 ≤ d*(h+r) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (add_nonneg hh hr)]

theorem maximum_root_weight {gap m p d : ℝ} (hg : 0 < gap) (hd : 0 ≤ d)
    (hm : 0 ≤ m) (h : gap+3*d ≤ (6-8*p)*m) : p < 3/4 := by
  by_contra! hx
  nlinarith only [h,hg,hd,mul_nonneg (show 0 ≤ 8*p-6 by linarith) hm]

theorem source_only_weight {gap m p d : ℝ} (hg : 0 < gap) (hd : 0 ≤ d)
    (hm : 0 ≤ m) (h : gap+3*d/2 ≤ (3-4*p)*m-4*p*m) : p < 3/8 := by
  by_contra! hx
  nlinarith only [h,hg,hd,mul_nonneg (show 0 ≤ 8*p-3 by linarith) hm]

theorem residual_envelope {s a r b : ℝ} (hs : 1 ≤ s) (har : s-1+r ≤ a)
    (hrb : r ≤ b) (hb : 0 ≤ b) :
    r*(s-1+b) ≤ b*a := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hrb) (show 0 ≤ s-1 by linarith),
    mul_nonneg hb (sub_nonneg.mpr har)]

theorem crossing_price {s r : ℝ} (hs : (27:ℝ)/16 ≤ s)
    (hr : r ≤ 9/11) :
    265*s*r ≤ 243*(s-1+r) := by
  have h1 := mul_nonneg (show 0 ≤ s-27/16 by linarith)
    (show 0 ≤ 243-265*r by linarith)
  nlinarith only [h1,hr]

theorem effective_weight : (3:ℝ)/8*(1+243/265)=381/530 := by norm_num

end FleetHelpers.MaximumRowDeletion
