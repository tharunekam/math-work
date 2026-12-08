import FreimanCoverNumerics

namespace E138Regularity.PhysicalProbeSampling

/-- The prescribed total list budget pays for every certificate chosen
by the physical cover. Both its prime-size requirement and its
ordinary output-width floor improve with a shorter actual list. -/
theorem original_planar_rank_envelope {P J N r : ℕ} {η : ℝ} (ep : 0<η) (pp : 1≤P)
    (count : J≤N) :
    let U := E138Regularity.Higher.uniformFreimanRank η r
    let R := max 1 ((J:ℝ)*(U:ℝ))
    let bound := max 1 ((N:ℝ)*(U:ℝ))
    let ρ := min 1 (η/(8*max 1 (U:ℝ)))
    (64*bound*Real.log (64/ρ)≤Real.log (P:ℝ) → 64*R*Real.log (64/ρ)≤Real.log (P:ℝ)) ∧
      Real.exp (Real.log (P:ℝ)/(64*bound))≤Real.exp (Real.log (P:ℝ)/(64*R)) := by
  intro U R bound ρ
  have positive : 0<ρ := lt_min zero_lt_one (div_pos ep (by positivity))
  have small : ρ≤1 := min_le_left _ _
  have one : 1≤64/ρ := (le_div_iff₀ positive).mpr (by linarith only [small])
  have mono : R≤bound := max_le_max_left 1 (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity))
  have rp : 0<R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have logpos : 0≤Real.log (P:ℝ) := Real.log_nonneg (by exact_mod_cast pp)
  constructor
  · intro room
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mono (by norm_num))
      (Real.log_nonneg one)).trans room
  · apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_left logpos (by positivity)
    exact mul_le_mul_of_nonneg_left mono (by norm_num)

end E138Regularity.PhysicalProbeSampling
