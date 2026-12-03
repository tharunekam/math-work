import MO485909Enumeration
import MO485909Matrix
import Mathlib.Analysis.SpecificLimits.Basic

open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

@[simp] theorem energy_zero : energy (0 : Algebra) = 0 := by
  simp [energy, trace]

theorem sequence_energy_finite (n : ℕ) : energy (sequence n) < ⊤ := by
  unfold sequence
  dsimp only
  split_ifs with h
  · rw [energy_row]
    simp
    positivity
  · simp

theorem sequence_energy_tendsto :
    Tendsto (fun n => energy (sequence n)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hw : Tendsto (fun j : ℕ => (2 ^ j : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa only [ENNReal.inv_pow] using
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (2 : ℝ≥0∞)⁻¹) (by norm_num))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hw ε hε)
  filter_upwards [eventually_sequence_stage_ge J] with n hn
  rcases hn with hz | hj
  · simp [hz]
  · unfold sequence
    dsimp only
    split_ifs with h
    · rw [energy_row]
      exact hJ _ hj
    · simp

theorem sequence_l2Norm_tendsto :
    Tendsto (fun n => l2Norm (sequence n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (energy (sequence n)).toReal) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp sequence_energy_tendsto
  simpa only [Function.comp_def, l2Norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp h

noncomputable def cutoff (J : ℕ) : Algebra :=
  ⟨fun j => if j < J then 1 else 1 - Matrix.single 0 0 (1 : ℂ),
    memℓp_infty_iff.mpr ⟨1, by
      rintro _ ⟨j, rfl⟩
      change ‖(if j < J then (1 : Block j) else 1 - Matrix.single 0 0 (1 : ℂ))‖ ≤ 1
      split_ifs
      · simp
      · exact block_compl_norm_le_one j 0⟩⟩

theorem cutoff_isStarProjection (J : ℕ) : IsStarProjection (cutoff J) := by
  have hp (j : ℕ) : IsStarProjection (cutoff J j) := by
    change IsStarProjection (if j < J then (1 : Block j)
      else 1 - Matrix.single 0 0 (1 : ℂ))
    split_ifs
    · exact IsStarProjection.one _
    · exact (block_diag_isStarProjection j 0).one_sub
  rw [isStarProjection_iff']
  constructor
  · apply lp.ext
    funext j
    exact (hp j).isIdempotentElem.eq
  · apply lp.ext
    funext j
    exact (hp j).isSelfAdjoint.star_eq

theorem trace_cutoff_compl (J : ℕ) :
    trace (1 - cutoff J) = ∑' n : ℕ, (2 ^ (n + J) : ℝ≥0∞)⁻¹ := by
  have hterm : trace (1 - cutoff J) =
      ∑' j : ℕ, if j < J then 0 else (2 ^ j : ℝ≥0∞)⁻¹ := by
    apply tsum_congr
    intro j
    change (2 ^ j : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (Matrix.trace ((1 : Block j) - cutoff J j)).re = _
    by_cases hj : j < J <;> simp [cutoff, hj]
  have hs : (∑ j ∈ Finset.range J,
      if j < J then (0 : ℝ≥0∞) else (2 ^ j : ℝ≥0∞)⁻¹) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Finset.mem_range.mp hj]
  have ht := Summable.sum_add_tsum_nat_add'
    (f := fun j : ℕ => if j < J then (0 : ℝ≥0∞) else (2 ^ j : ℝ≥0∞)⁻¹)
    (k := J) ENNReal.summable
  rw [hs, zero_add] at ht
  rw [hterm, ← ht]
  apply tsum_congr
  intro n
  simp [Nat.not_lt.mpr (Nat.le_add_left J n)]

theorem trace_cutoff_compl_tendsto :
    Tendsto (fun J => trace (1 - cutoff J)) atTop (𝓝 0) := by
  simp_rw [trace_cutoff_compl]
  exact ENNReal.tendsto_sum_nat_add (fun j : ℕ => (2 ^ j : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.inv_pow])

theorem cutoff_mul_row_zero (J j : ℕ) (k : Fin (2 ^ j)) (hj : J ≤ j) :
    cutoff J * row j k = 0 := by
  apply lp.ext
  funext l
  change cutoff J l * row j k l = 0
  by_cases hl : l = j
  · subst l
    rw [row_block]
    change (if j < J then (1 : Block j) else 1 - Matrix.single 0 0 (1 : ℂ)) *
      Matrix.single 0 k (1 : ℂ) = 0
    rw [if_neg (not_lt.mpr hj)]
    exact block_compl_mul_single j 0 k
  · simp [row_block_ne j k hl]

theorem cutoff_mul_sequence_eventually_zero (J : ℕ) :
    ∀ᶠ n in atTop, cutoff J * sequence n = 0 := by
  filter_upwards [eventually_sequence_stage_ge J] with n hn
  rcases hn with hz | hj
  · simp [hz]
  · unfold sequence
    dsimp only
    split_ifs with h
    · exact cutoff_mul_row_zero J _ _ hj
    · simp

theorem sequence_bilaterallyAlmostUniformlyZero :
    BilaterallyAlmostUniformlyZero sequence := by
  intro ε hε
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨J, hJ⟩ := (trace_cutoff_compl_tendsto.eventually (gt_mem_nhds hε')).exists
  refine ⟨cutoff J, cutoff_isStarProjection J, hJ, ?_⟩
  apply (tendsto_congr' ?_).mpr tendsto_const_nhds
  filter_upwards [cutoff_mul_sequence_eventually_zero J] with n hn
  simp [hn]

end OMA.S_mo_485909
