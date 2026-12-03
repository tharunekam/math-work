import Mo238755.Defs

noncomputable section

namespace OMA.MO238755Counterexample

open scoped ContDiff

/-- Smoothly extend the negative square root from the required positive interval. -/
theorem exists_profile :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
      ∀ u ∈ Set.Ioo (1 / 16 : ℝ) (1 / 4 : ℝ), q u = -Real.sqrt u := by
  let rad : ℝ → ℝ := fun u =>
    1 / 32 + (u - 1 / 32) * Real.smoothTransition (32 * u - 1)
  have hs : ContDiff ℝ ∞ rad := by
    dsimp only [rad]
    fun_prop
  have hp (u : ℝ) : 0 < rad u := by
    dsimp only [rad]
    by_cases hu : u ≤ 1 / 32
    · rw [Real.smoothTransition.zero_of_nonpos (show 32 * u - 1 ≤ 0 by linarith)]
      norm_num
    · exact add_pos_of_pos_of_nonneg (by norm_num)
        (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
  refine ⟨fun u => -Real.sqrt (rad u), (hs.sqrt (fun u => (hp u).ne')).neg, ?_⟩
  intro u hu
  have ha : 1 / 16 < u := hu.1
  have hr : rad u = u := by
    dsimp only [rad]
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 32 * u - 1 by linarith)]
    ring
  change -Real.sqrt (rad u) = -Real.sqrt u
  rw [hr]

theorem contDiff_phi (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (phi q) := by
  unfold phi
  exact contDiff_id.add (hq.comp (contDiff_id.pow 2))

end OMA.MO238755Counterexample
