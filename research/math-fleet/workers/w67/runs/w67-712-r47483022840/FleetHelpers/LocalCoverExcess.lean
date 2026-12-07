import Mathlib

namespace FleetHelpers.LocalCoverExcess

theorem sum_excess {ι : Type*} (s : Finset ι) (w e : ι → ℝ) (P C : ℝ)
    (h : C + ∑ i ∈ s, w i * P < ∑ i ∈ s, w i * e i) :
    C + ∑ i ∈ s, w i * max (P - e i) 0 <
      ∑ i ∈ s, w i * max (e i - P) 0 := by
  have he (i : ι) : w i * max (e i - P) 0 - w i * max (P - e i) 0 =
      w i * e i - w i * P := by
    by_cases hle : e i ≤ P
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
      ring
    · have hge := le_of_lt (lt_of_not_ge hle)
      rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]
      ring
  have hh : (∑ i ∈ s, (w i * max (e i - P) 0 - w i * max (P - e i) 0)) =
      ∑ i ∈ s, (w i * e i - w i * P) := Finset.sum_congr rfl (fun i _ => he i)
  simp only [Finset.sum_sub_distrib] at hh
  linarith

theorem some_overpriced {ι : Type*} (s : Finset ι) (w e : ι → ℝ) (P : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∑ i ∈ s, w i * P < ∑ i ∈ s, w i * e i) :
    ∃ i ∈ s, P < e i := by
  by_contra! hn
  exact (not_lt_of_ge (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hn i hi) (hw i hi))) h

theorem local_size_defect {source factor price total clipped complete : ℝ}
    (hsource : 0 < source) (hfactor : 0 ≤ factor)
    (h : total < factor * complete * (price / source))
    (hclip : complete * price ≤ clipped) :
    total * source < factor * clipped := by
  have he : factor * complete * (price / source) =
      (factor * (complete * price)) / source := by ring
  rw [he] at h
  exact ((lt_div_iff₀ hsource).mp h).trans_le
    (mul_le_mul_of_nonneg_left hclip hfactor)

noncomputable def clipped (t u : ℝ) : ℝ := if u ≤ t then 1 else t / u

theorem clipped_mul {t u : ℝ} (ht : 0 ≤ t) : clipped t u * u = min t u := by
  by_cases h : u ≤ t
  · simp [clipped, h, min_eq_right h]
  · have htu : t < u := lt_of_not_ge h
    rw [clipped, if_neg h, min_eq_left htu.le, div_mul_cancel₀ _ (ht.trans_lt htu).ne']

theorem clipped_completion {t u h : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hh : h ≤ u) :
    h * clipped t u ≤ min t u := by
  have hn : 0 ≤ clipped t u := by
    by_cases hcmp : u ≤ t
    · simp [clipped, hcmp]
    · simpa only [clipped, if_neg hcmp] using div_nonneg ht hu
  calc
    h * clipped t u ≤ u * clipped t u := mul_le_mul_of_nonneg_right hh hn
    _ = min t u := by rw [mul_comm, clipped_mul ht]

end FleetHelpers.LocalCoverExcess
