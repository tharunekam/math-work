import W28Goal
import Mathlib

namespace MathFleet.W28.IndependentMasks

private theorem average_pair (ps : List ℝ) (f g : List Bool → ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1 / 2)
    (h : ∀ w : List Bool, w.length = ps.length → f w + g w ≤ 1) :
    average ps f + average ps g ≤ 1 := by
  induction ps generalizing f g with
  | nil => exact h [] rfl
  | cons p ps ih =>
    have hb := hp p (by simp)
    have hr : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 / 2 := by
      intro q hq
      exact hp q (by simp [hq])
    have h0 := ih (fun w => f (false :: w)) (fun w => g (false :: w)) hr
      (by intro w hw; exact h (false :: w) (by simpa using hw))
    have h1 := ih (fun w => f (true :: w)) (fun w => g (true :: w)) hr
      (by intro w hw; exact h (true :: w) (by simpa using hw))
    have hbar : 0 ≤ 1 - p := by linarith [hb.2]
    simp only [average]
    nlinarith [mul_nonneg hbar (sub_nonneg.mpr h0), mul_nonneg hb.1 (sub_nonneg.mpr h1)]

/-- The indicator version says that the mass on an independent set away
from its modal mask is at most the mass outside the set. -/
theorem independent_set_modal_mass (ps : List ℝ) (f : List Bool → ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1 / 2) (hf : independentValues ps f) :
    0 ≤ modalContribution ps f ∧ 2 * average ps f ≤ 1 + modalContribution ps f := by
  induction ps generalizing f with
  | nil =>
    change 0 ≤ f [] ∧ 2 * f [] ≤ 1 + f []
    exact ⟨hf.1, by linarith [hf.2]⟩
  | cons p ps ih =>
    have hb := hp p (by simp)
    have hr : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 / 2 := by
      intro q hq
      exact hp q (by simp [hq])
    rcases hf with ⟨hf0, _, hedge⟩
    have h0 := ih (fun w => f (false :: w)) hr hf0
    have hpair := average_pair ps (fun w => f (false :: w)) (fun w => f (true :: w)) hr hedge
    have hbar : 0 ≤ 1 - p := by linarith [hb.2]
    have hhalf : 0 ≤ 1 - 2 * p := by linarith [hb.2]
    constructor
    · exact mul_nonneg hbar h0.1
    · simp only [average, modalContribution]
      nlinarith [mul_nonneg hhalf (sub_nonneg.mpr h0.2),
        mul_nonneg hb.1 (sub_nonneg.mpr hpair), mul_nonneg hb.1 h0.1]

end MathFleet.W28.IndependentMasks
