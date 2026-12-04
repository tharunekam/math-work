import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Extremal translated-window counts from a nontrivial Fourier coefficient. -/

open scoped BigOperators

namespace W38.WindowOscillation

variable {I J G : Type*}

private theorem nonneg_weight_bound [Fintype I] (a : I → ℝ) (w : I → ℂ)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖∑ i, (a i : ℂ) * w i‖ ≤ ∑ i, a i := by
  calc
    _ ≤ ∑ i, ‖(a i : ℂ) * w i‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_of_nonneg (ha i)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw i) (ha i)

/-- A zero-sum weight detects the total deficit from any pointwise upper bound. -/
theorem upper_spectral_defect [Fintype I] (Y : I → ℝ) (w : I → ℂ)
    (hw₀ : ∑ i, w i = 0) (hw : ∀ i, ‖w i‖ ≤ 1)
    (U : ℝ) (hU : ∀ i, Y i ≤ U) :
    ‖∑ i, (Y i : ℂ) * w i‖ ≤ (Fintype.card I : ℝ) * U - ∑ i, Y i := by
  have he : (∑ i, ((U - Y i : ℝ) : ℂ) * w i) = -(∑ i, (Y i : ℂ) * w i) := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hw₀, mul_zero, zero_sub]
  have h := nonneg_weight_bound (fun i => U - Y i) w (fun i => sub_nonneg.mpr (hU i)) hw
  change ‖∑ i, ((U - Y i : ℝ) : ℂ) * w i‖ ≤ ∑ i, (U - Y i) at h
  rw [he, norm_neg, Finset.sum_sub_distrib] at h
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- The corresponding total excess above any pointwise lower bound. -/
theorem lower_spectral_defect [Fintype I] (Y : I → ℝ) (w : I → ℂ)
    (hw₀ : ∑ i, w i = 0) (hw : ∀ i, ‖w i‖ ≤ 1)
    (B : ℝ) (hB : ∀ i, B ≤ Y i) :
    ‖∑ i, (Y i : ℂ) * w i‖ ≤ (∑ i, Y i) - (Fintype.card I : ℝ) * B := by
  have he : (∑ i, ((Y i - B : ℝ) : ℂ) * w i) = ∑ i, (Y i : ℂ) * w i := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hw₀, mul_zero, sub_zero]
  have h := nonneg_weight_bound (fun i => Y i - B) w (fun i => sub_nonneg.mpr (hB i)) hw
  change ‖∑ i, ((Y i - B : ℝ) : ℂ) * w i‖ ≤ ∑ i, (Y i - B) at h
  rw [he, Finset.sum_sub_distrib] at h
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- The maximum and the minimum each deviate from the mean by at least the
normalized modulus of any nontrivial unit-character coefficient. -/
theorem character_window_extrema [AddCommGroup G] [Fintype G]
    (Y : G → ℝ) (χ : AddChar G ℂ) (hχ : χ ≠ 0) (hunit : ∀ t, ‖χ t‖ = 1) :
    ∃ a b : G, (∀ t, Y b ≤ Y t ∧ Y t ≤ Y a) ∧
      (∑ t, Y t) / Fintype.card G + ‖∑ t, (Y t : ℂ) * χ t‖ / Fintype.card G ≤ Y a ∧
      Y b ≤ (∑ t, Y t) / Fintype.card G - ‖∑ t, (Y t : ℂ) * χ t‖ / Fintype.card G := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ Y Finset.univ_nonempty
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ Y Finset.univ_nonempty
  have hw₀ : (∑ t, χ t) = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hχ
  have hw (t : G) : ‖χ t‖ ≤ 1 := (hunit t).le
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hU := upper_spectral_defect Y χ hw₀ hw (Y a) (fun t => ha t (Finset.mem_univ t))
  have hB := lower_spectral_defect Y χ hw₀ hw (Y b) (fun t => hb t (Finset.mem_univ t))
  refine ⟨a, b, fun t => ⟨hb t (Finset.mem_univ t), ha t (Finset.mem_univ t)⟩, ?_, ?_⟩
  · rw [← add_div, div_le_iff₀ hcard]
    nlinarith only [hU]
  · rw [← sub_div, le_div_iff₀ hcard]
    nlinarith only [hB]

/-- The character coefficient of a finite sum of positive translates. Offsets
are indexed by a finite set, so an interval may be supplied as `Finset.range L`. -/
theorem shifted_window_character_sum [AddCommGroup G] [Fintype G]
    (χ : AddChar G ℂ) (f : G → ℂ) (T : Finset J) (offset : J → G) :
    (∑ t : G, (∑ i ∈ T, f (t + offset i)) * χ t) =
      (∑ s : G, f s * χ s) * ∑ i ∈ T, χ (-offset i) := by
  classical
  have hshift (i : J) : (∑ t : G, f (t + offset i) * χ t) =
      (∑ s : G, f s * χ s) * χ (-offset i) := by
    have htrans : (∑ t : G, f (t + offset i) * χ (t + offset i)) = ∑ s : G, f s * χ s := by
      exact Fintype.sum_equiv (Equiv.addRight (offset i)) _ _ (fun _ => rfl)
    calc
      _ = ∑ t : G, (f (t + offset i) * χ (t + offset i)) * χ (-offset i) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [mul_assoc, ← χ.map_add_eq_mul]
        simp
      _ = _ := by rw [← Finset.sum_mul, htrans]
  calc
    _ = ∑ t : G, ∑ i ∈ T, f (t + offset i) * χ t := by simp_rw [Finset.sum_mul]
    _ = ∑ i ∈ T, ∑ t : G, f (t + offset i) * χ t := Finset.sum_comm
    _ = ∑ i ∈ T, (∑ s : G, f s * χ s) * χ (-offset i) :=
      Finset.sum_congr rfl (fun i _ => hshift i)
    _ = _ := by rw [Finset.mul_sum]

/-- Exact factorization for the number of marks in each shifted window. -/
theorem shifted_window_count_character_sum [AddCommGroup G] [Fintype G] [DecidableEq G]
    (χ : AddChar G ℂ) (S : Finset G) (T : Finset J) (offset : J → G) :
    (∑ t : G, (((T.filter (fun i => t + offset i ∈ S)).card : ℕ) : ℂ) * χ t) =
      (∑ s ∈ S, χ s) * ∑ i ∈ T, χ (-offset i) := by
  classical
  let f : G → ℂ := fun s => if s ∈ S then 1 else 0
  have hwindow (t : G) :
      (((T.filter (fun i => t + offset i ∈ S)).card : ℕ) : ℂ) = ∑ i ∈ T, f (t + offset i) := by
    calc
      _ = ∑ _i ∈ T.filter (fun i => t + offset i ∈ S), (1 : ℂ) := by simp
      _ = _ := by simp only [Finset.sum_filter, f]
  have hmarks : (∑ s : G, f s * χ s) = ∑ s ∈ S, χ s := by
    calc
      _ = ∑ s : G, if s ∈ S then χ s else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : s ∈ S <;> simp [f, hs]
      _ = _ := by rw [Finset.sum_ite_mem_eq]; simp
  simp_rw [hwindow]
  rw [shifted_window_character_sum, hmarks]

end W38.WindowOscillation
