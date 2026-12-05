import W390UnequalHost
import W390GeneralQuartic

/-! A quartic upper bound for the registered removal threshold from the
nine-vertex witness with unequal class sizes. -/

namespace W390UnequalQuartic

open W390ObstructionScale W390GeneralQuartic

private theorem reciprocal_profile (m : ℕ) (hm : 19 ≤ m) (η δ : ℝ)
    (hη : 0 < η) (hδ : 0 ≤ δ) (valid : ValidAt η δ)
    (above : η < edit 122974560 1277 3416 (m : ℝ)⁻¹) :
    δ ≤ bad 1277 3416 454757198760 (m : ℝ)⁻¹ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have den : 0 < 3416+1277*(m : ℝ) := by positivity
  have split : 1277+3416*(m : ℝ)⁻¹ = (3416+1277*(m : ℝ))/(m : ℝ) := by
    field_simp [hmR.ne'] <;> ring
  have edit_eq : edit 122974560 1277 3416 (m : ℝ)⁻¹ =
      6*(122974560*(m : ℝ)^2)/(3416+1277*(m : ℝ))^3 := by
    unfold edit
    rw [split]
    field_simp [hmR.ne', den.ne'] <;> ring
  have bad_eq : bad 1277 3416 454757198760 (m : ℝ)⁻¹ =
      24*454757198760/(3416+1277*(m : ℝ))^4 := by
    unfold bad
    rw [split]
    field_simp [hmR.ne', den.ne'] <;> ring
  have family : ScaledWitness (3416+1277*m) 454757198760 (122974560*m^2) := by
    simpa only [mul_one, one_mul, one_pow] using W390UnequalHost.scaled 1 m (by decide) (by omega)
  rw [edit_eq] at above
  have edit_bound := (lt_div_iff₀ (pow_pos den 3)).mp above
  have result := necessary_counts (3416+1277*m) 454757198760 (122974560*m^2)
    (by omega) family η δ hη.le hδ valid (by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using edit_bound)
  rw [bad_eq]
  apply (le_div_iff₀ (pow_pos den 4)).2
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using result

/-- Every admissible nonnegative threshold has a quartic ratio with right
limsup at most the rational coefficient of the unequal-weight witness. -/
theorem quartic_bound (δ : ℝ → ℝ) (nonneg : ∀ η > 0, 0 ≤ δ η)
    (valid : ∀ η > 0, ValidAt η (δ η)) :
    ∀ ε > (0 : ℝ), ∃ radius : ℝ, 0 < radius ∧ ∀ η : ℝ, 0 < η → η < radius →
      δ η / η^4 < 7071754542691821417816481/27156593190933725184000 + ε := by
  intro ε hε
  obtain ⟨radius, pos, bound⟩ := W390GeneralQuartic.quartic_threshold 122974560 1277 3416 454757198760
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    19 ValidAt reciprocal_profile ε hε
  have ratio : (454757198760 : ℝ)*1277^8/(54*122974560^4) =
      7071754542691821417816481/27156593190933725184000 := by norm_num
  refine ⟨radius, pos, ?_⟩
  intro η hη small
  rw [← ratio]
  exact bound η (δ η) hη small (nonneg η hη) (valid η hη)

end W390UnequalQuartic
