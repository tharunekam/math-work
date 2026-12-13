import Mathlib

open scoped BigOperators

namespace FleetHelpers.OccupancySelectedClockQuarterRefinement

theorem chord_lower (a b f0 f1 u value : ℚ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : a ≤ f0) (hb : b ≤ f1)
    (hc : (1-u)*f0 + u*f1 ≤ value) : (1-u)*a + u*b ≤ value := by
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu1))
    (mul_le_mul_of_nonneg_left hb hu0)) hc

theorem weighted_lower {ι : Type*} (s : Finset ι) (w lo hi : ι → ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, lo i ≤ hi i) :
    ∑ i ∈ s, w i * lo i ≤ ∑ i ∈ s, w i * hi i := by
  exact Finset.sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (h i hi') (hw i hi'))

theorem normalized_lower (lo hi den : ℚ) (h : lo ≤ hi) (hd : 0 ≤ den) :
    lo / den ≤ hi / den := div_le_div_of_nonneg_right h hd

theorem four_cell_partition (a b c d e : ℚ) :
    (b-a)+(c-b)+(d-c)+(e-d)=e-a := by ring

theorem exact_rank14_gap5_gain :
    (997680192472581230931667247940 : ℚ) / 10^30 <
      997680192473535377757948709015 / 10^30 := by norm_num

theorem exact_rank14_gap6_gain :
    (999165554030904675467810318134 : ℚ) / 10^30 <
      999165554031060455700813552199 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockQuarterRefinement
