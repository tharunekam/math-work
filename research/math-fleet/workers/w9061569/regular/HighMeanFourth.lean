import Mathlib

namespace Erdos552

theorem high_mean_fourth_gram_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → ι → ℝ) (hbin : ∀ i j, i ≠ j → B i j = 0 ∨ B i j = 1) :
    (∑ i, ∑ j, (B i j)^2) =
      ∑ i, ∑ j, (if i = j then (B i j)^2 else B i j) := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i = j
  · simp [h]
  · rcases hbin i j h with h0 | h1
    · simp [h, h0]
    · simp [h, h1]

theorem high_mean_fourth_pair_moment (p : ℝ) :
    p*(1-p)^2+(1-p)*p^2-(p*(1-p))^2 =
      p*(1-p)*(1-p*(1-p)) := by ring

theorem high_mean_fourth_saturation (gamma low capture : ℝ)
    (hg : 0 < gamma) (hc : gamma/4 ≤ capture)
    (hs : capture^2 ≤ gamma*(3/16)*low) :
    gamma/3 ≤ low := by
  have hcap : gamma^2/16 ≤ capture^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ capture+gamma/4 by linarith)]
  by_contra h
  have hpos : 0 < gamma*(gamma/3-low) := by
    apply mul_pos hg
    linarith
  nlinarith

theorem high_mean_fourth_clipped (gamma high low clipped : ℝ)
    (hh : high = gamma/2) (hl : gamma/3 ≤ low)
    (ht : clipped+high+low = gamma) :
    clipped ≤ gamma/6 := by linarith

theorem high_mean_fourth_count (gamma clipped mass : ℝ)
    (hg : 0 < gamma) (hm : gamma*mass ≤ clipped)
    (hc : clipped ≤ gamma/6) : mass ≤ 1/6 := by
  by_contra h
  have hpos : 0 < gamma*(mass-1/6) := by
    apply mul_pos hg
    linarith
  nlinarith

theorem high_mean_fourth_exception (cap mass outside : ℝ)
    (hc : 0 ≤ cap) (hm : mass ≤ 1/6)
    (he : 1/2 ≤ cap*mass+outside) :
    1/2-cap/6 ≤ outside := by
  nlinarith [mul_nonneg hc (show 0 ≤ 1/6-mass by linarith)]

end Erdos552

#print axioms Erdos552.high_mean_fourth_gram_square
#print axioms Erdos552.high_mean_fourth_pair_moment
#print axioms Erdos552.high_mean_fourth_saturation
#print axioms Erdos552.high_mean_fourth_clipped
#print axioms Erdos552.high_mean_fourth_count
#print axioms Erdos552.high_mean_fourth_exception
