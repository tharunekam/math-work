import Mathlib

noncomputable section

open scoped BigOperators

namespace WastlundGhostAggregate

/-- Scaling the unscaled rare contribution consumes exactly `d` powers of `h`. -/
theorem scaled_rare_error {h B : ℝ} (hh : 0 < h) (n d : ℕ) (rare : ℂ)
    (hrare : ‖rare‖ ≤ (n.choose (d + 1) : ℝ) * (h * B) ^ (d + 1)) :
    ‖(h ^ d)⁻¹ • rare‖ ≤ h * B ^ (d + 1) * (n.choose (d + 1) : ℝ) := by
  have hp : 0 < h ^ d := pow_pos hh d
  have hi : 0 ≤ (h ^ d)⁻¹ := (inv_pos.mpr hp).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi]
  calc
    _ ≤ (h ^ d)⁻¹ * ((n.choose (d + 1) : ℝ) * (h * B) ^ (d + 1)) :=
      mul_le_mul_of_nonneg_left hrare hi
    _ = _ := by
      rw [mul_pow, pow_succ h d]
      field_simp [hp.ne'] <;> ring

/-- The exact-size strata on a finite board contribute one error per subset. -/
theorem stratum_sum_error {ι : Type*} (board : Finset ι) (d : ℕ)
    (error : Finset ι → ℂ) (bound : ℝ)
    (herror : ∀ S ∈ board.powersetCard d, ‖error S‖ ≤ bound) :
    ‖∑ S ∈ board.powersetCard d, error S‖ ≤ (board.card.choose d : ℝ) * bound := by
  classical
  calc
    _ ≤ ∑ S ∈ board.powersetCard d, ‖error S‖ := norm_sum_le _ _
    _ ≤ ∑ _S ∈ board.powersetCard d, bound := Finset.sum_le_sum herror
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

/-- Aggregate the unscaled complex contributions from all exact-size strata
and the unscaled remainder. The same formula includes `d = 0` and `d = board.card`. -/
theorem scaled_total_error {ι : Type*} (board : Finset ι) (d : ℕ) {h B : ℝ}
    (hh : 0 < h) (current limit : Finset ι → ℂ) (rare : ℂ)
    (hstratum : ∀ S ∈ board.powersetCard d,
      ‖(h ^ d)⁻¹ • current S - limit S‖ ≤ h * (board.card : ℝ) * B ^ (d + 1))
    (hrare : ‖rare‖ ≤ (board.card.choose (d + 1) : ℝ) * (h * B) ^ (d + 1)) :
    ‖(h ^ d)⁻¹ • ((∑ S ∈ board.powersetCard d, current S) + rare) -
        ∑ S ∈ board.powersetCard d, limit S‖ ≤
      h * B ^ (d + 1) * ((board.card : ℝ) * (board.card.choose d : ℝ) +
        (board.card.choose (d + 1) : ℝ)) := by
  classical
  have heq : (h ^ d)⁻¹ • ((∑ S ∈ board.powersetCard d, current S) + rare) -
      (∑ S ∈ board.powersetCard d, limit S) =
      (∑ S ∈ board.powersetCard d, ((h ^ d)⁻¹ • current S - limit S)) +
        (h ^ d)⁻¹ • rare := by
    rw [smul_add, Finset.smul_sum, Finset.sum_sub_distrib]
    abel
  rw [heq]
  calc
    _ ≤ ‖∑ S ∈ board.powersetCard d, ((h ^ d)⁻¹ • current S - limit S)‖ +
        ‖(h ^ d)⁻¹ • rare‖ := norm_add_le _ _
    _ ≤ (board.card.choose d : ℝ) * (h * (board.card : ℝ) * B ^ (d + 1)) +
        h * B ^ (d + 1) * (board.card.choose (d + 1) : ℝ) :=
      add_le_add (stratum_sum_error board d _ _ hstratum)
        (scaled_rare_error hh board.card d rare hrare)
    _ = _ := by ring

end WastlundGhostAggregate
