import Mathlib

/-!
# Two-step obstruction to perfect signed packing

This is the arithmetic and finite-sum part of a spectral argument. Its recurrence,
nonvanishing under doubling, and exact mean are explicit hypotheses. This module
does not identify these hypotheses with the spectrum of a B3 set.
-/

open scoped BigOperators

namespace W34PerfectRecurrence

/-- A small mode would jump to the maximum, then exceed it on the next step. -/
theorem two_step_gt {m x y z : ℝ} (hm : 2 < m)
    (hy : y = (x - (2*m-2))^2)
    (hz : 0 < y → z = (y - (2*m-2))^2)
    (hycap : y ≤ m^2) (hzcap : z ≤ m^2) : m-2 < x := by
  by_contra! hx
  have hm0 : 0 < m := by linarith
  have ha : 0 ≤ (2*m-2-x) - m := by linarith
  have hb : 0 ≤ (2*m-2-x) + m := by linarith
  have hge : m^2 ≤ y := by nlinarith [mul_nonneg ha hb]
  have he : y = m^2 := le_antisymm hycap hge
  have hyp : 0 < y := by rw [he]; positivity
  have hez := hz hyp
  rw [he] at hez
  have hc : m < m^2-(2*m-2) := by
    nlinarith [mul_pos (show 0 < m-1 by linarith) (show 0 < m-2 by linarith)]
  have hd : 0 < m^2-(2*m-2)+m := by linarith
  nlinarith [mul_pos (sub_pos.mpr hc) hd]

/-- Principal-character subtraction at the hypothetical perfect group order. -/
theorem perfect_weighted_mean {m M : ℝ}
    (hM : 2*M = m^3-m^2+2*m) :
    M*m^2-m^4 = (M*m-m^2)*(m-2) := by
  linear_combination m * hM

/-- No nonnegative finite spectrum with the stated nonzero doubling rule can have
both the perfect recurrence and its required weighted mean. -/
theorem perfect_moments_impossible {ι : Type*}
    (S : Finset ι) (d : ι → ι) (q : ι → ℝ) (m : ℝ) (hm : 2 < m)
    (hd : ∀ i ∈ S, d i ∈ S)
    (hn : ∀ i ∈ S, 0 ≤ q i) (hcap : ∀ i ∈ S, q i ≤ m^2)
    (hpos : ∃ i ∈ S, 0 < q i)
    (hdpos : ∀ i ∈ S, 0 < q i → 0 < q (d i))
    (hrec : ∀ i ∈ S, 0 < q i → q (d i) = (q i-(2*m-2))^2)
    (hmean : (∑ i ∈ S, q i * q (d i)) = (∑ i ∈ S, q i) * (m-2)) :
    False := by
  have hgt (i : ι) (hi : i ∈ S) (hq : 0 < q i) : m-2 < q (d i) := by
    have hi1 := hd i hi
    have hi2 := hd (d i) hi1
    have hi3 := hd (d (d i)) hi2
    exact two_step_gt hm (hrec (d i) hi1 (hdpos i hi hq))
      (hrec (d (d i)) hi2) (hcap (d (d i)) hi2) (hcap (d (d (d i))) hi3)
  have hlt : (∑ i ∈ S, q i * (m-2)) < ∑ i ∈ S, q i * q (d i) := by
    apply Finset.sum_lt_sum
    · intro i hi
      by_cases hp : 0 < q i
      · exact (mul_lt_mul_of_pos_left (hgt i hi hp) hp).le
      · have hzero : q i = 0 := le_antisymm (le_of_not_gt hp) (hn i hi)
        simp only [hzero, zero_mul, le_refl]
    · obtain ⟨i, hi, hp⟩ := hpos
      exact ⟨i, hi, mul_lt_mul_of_pos_left (hgt i hi hp) hp⟩
  rw [Finset.sum_mul] at hmean
  exact (ne_of_gt hlt) hmean

end W34PerfectRecurrence
