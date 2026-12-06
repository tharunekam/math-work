import OMAStatements.S_wp_hodge_conjecture
import Mathlib.Algebra.Algebra.Rat

/-! # Rational linear period tests for the registered Hodge problem -/

namespace W863Periods

open OMA.S_wp_hodge_conjecture

/-- Evaluate a fixed ambient form on a rational singular chain. -/
noncomputable def periodFunctional {n j : ℕ} (ω : AmbientForm (HSpace n) j) :
    Chain j (HSpace n) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriod ω)

theorem periodFunctional_apply {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (c : Chain j (HSpace n)) : periodFunctional ω c = period ω c := by
  simp only [periodFunctional, Finsupp.linearCombination_apply, period, Rat.smul_def]

/-- Chains passing every closed off-diagonal period test on the given variety. -/
noncomputable def diagonalPeriods {n : ℕ} (X : Set (HSpace n)) (d k : ℕ) :
    Submodule ℚ (Chain (2 * k) (HSpace n)) :=
  ⨅ ω : {f : AmbientForm (HSpace n) (2 * k) // OffDiagonalTest X d k f},
    (periodFunctional ω.1).ker

theorem mem_diagonalPeriods_iff {n : ℕ} (X : Set (HSpace n)) (d k : ℕ)
    (c : Chain (2 * k) (HSpace n)) :
    c ∈ diagonalPeriods X d k ↔
      ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0 := by
  simp only [diagonalPeriods, Submodule.mem_iInf, LinearMap.mem_ker, periodFunctional_apply]
  exact ⟨fun h ω hω => h ⟨ω, hω⟩, fun h ω => h ω.1 ω.2⟩

end W863Periods
