import Mathlib

namespace OMA.CoinAnalytic489584

/-- A trapezoid on [l,h] with a flat top on [a,b]. -/
noncomputable def momentWindow (l a b h x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - l) / (a - l)) ((h - x) / (h - b))))

theorem momentWindow_continuous (l a b h : ℝ) :
    Continuous (momentWindow l a b h) := by
  unfold momentWindow
  fun_prop

theorem momentWindow_bounds (l a b h x : ℝ) :
    0 ≤ momentWindow l a b h x ∧ momentWindow l a b h x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem momentWindow_zero {l a b h x : ℝ} (hla : l < a) (hbh : b < h)
    (hx : x ≤ l ∨ h ≤ x) : momentWindow l a b h x = 0 := by
  unfold momentWindow
  apply max_eq_left
  apply le_trans (min_le_right _ _)
  rcases hx with hx | hx
  · exact le_trans (min_le_left _ _)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hla.le))
  · exact le_trans (min_le_right _ _)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hbh.le))

theorem momentWindow_one {l a b h x : ℝ} (hla : l < a) (hbh : b < h)
    (hax : a ≤ x) (hxb : x ≤ b) : momentWindow l a b h x = 1 := by
  have h₁ : 1 ≤ (x - l) / (a - l) :=
    (le_div_iff₀ (sub_pos.mpr hla)).mpr (by linarith)
  have h₂ : 1 ≤ (h - x) / (h - b) :=
    (le_div_iff₀ (sub_pos.mpr hbh)).mpr (by linarith)
  rw [momentWindow, min_eq_left (le_min h₁ h₂), max_eq_right zero_le_one]

/-- The polynomial is nonpositive outside the cell, at most one everywhere
on the unit interval, and within 2ε of one on the central plateau. -/
theorem exists_moment_window_minorant {l a b h ε : ℝ} (hla : l < a)
    (hbh : b < h) (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (-2 * ε ≤ P.eval x ∧ P.eval x ≤ 1) ∧
      ((x ≤ l ∨ h ≤ x) → P.eval x ≤ 0) ∧
      ((a ≤ x ∧ x ≤ b) → 1 - 2 * ε ≤ P.eval x) := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 1
    (momentWindow l a b h) (momentWindow_continuous l a b h).continuousOn ε hε
  refine ⟨Q - Polynomial.C ε, ?_⟩
  intro x hx
  have h₁ := (abs_lt.mp (hQ x hx)).1
  have h₂ := (abs_lt.mp (hQ x hx)).2
  have hb := momentWindow_bounds l a b h x
  simp only [Polynomial.eval_sub, Polynomial.eval_C]
  refine ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_, ?_⟩
  · intro ho
    rw [momentWindow_zero hla hbh ho] at h₂
    linarith
  · intro hi
    rw [momentWindow_one hla hbh hi.1 hi.2] at h₁
    linarith

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.momentWindow_continuous
#print axioms OMA.CoinAnalytic489584.momentWindow_bounds
#print axioms OMA.CoinAnalytic489584.momentWindow_zero
#print axioms OMA.CoinAnalytic489584.momentWindow_one
#print axioms OMA.CoinAnalytic489584.exists_moment_window_minorant
