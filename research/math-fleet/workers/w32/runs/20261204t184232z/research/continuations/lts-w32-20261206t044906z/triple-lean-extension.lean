import Mathlib

namespace Fleet661

/-- The algebraic distinct-slot term, expressed as a sum over repeated-slot
partitions after the combinatorial decomposition. -/
theorem triple_distinct_slot_rearrangement (W V U D : ℝ)
    (h : W^3 = D + 3*(W*V-U) + U) :
    D = W^3-3*W*V+2*U := by
  linarith

/-- Final arithmetic of the spatial triple lower bound, after convexity and
group counting have been established. -/
theorem triple_spatial_group_budget (eta n g m C : ℝ)
    (hn : 0 < n) (hg : 0 < g) (hm : 0 < m)
    (he : 0 ≤ eta) (hc : 0 ≤ C)
    (hgm : g*m ≤ 2*n)
    (h : eta^3*n^3 ≤ 8*(g*m)^2*C) :
    eta^3*n ≤ 32*C := by
  have hs : (g*m)^2 ≤ (2*n)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hgm) (show 0 ≤ 2*n+g*m by positivity)]
  have hh : eta^3*n^3 ≤ 32*C*n^2 := by
    calc
      _ ≤ 8*(g*m)^2*C := h
      _ ≤ 8*(2*n)^2*C := by gcongr
      _ = _ := by ring
  have hpos : 0 < n^2 := by positivity
  by_contra! hbad
  have hz := mul_lt_mul_of_pos_right hbad hpos
  nlinarith only [hh, hz]

end Fleet661
