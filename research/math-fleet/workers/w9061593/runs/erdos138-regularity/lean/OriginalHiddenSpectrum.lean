import ObservableMarkedGraph
import TrueOriginalScalarBohrCharts

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Every hidden-label tuple is integrated using its actual original marginal
weights. The resulting observable depends on the physical probes, common form
and intercept, and the original empirical marks alone. -/
noncomputable def originalHiddenSpectrum {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type*} [Fintype I]
    (μ : ZMod p × (I → ZMod q) → ℝ) (u : Fin 4096 → ZMod p) (a : I → ZMod q)
    (b : ZMod q) (L : ℕ) (t : ZMod p) : ℂ :=
  ∑ w : Fin 4096 → (I → ZMod q), ((∏ j, μ (u j,w j)):ℝ)*
    complexCorrelation (fun z => (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ)) t

theorem hidden_spectrum_original_fourier {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type*} [Fintype I]
    (μ : ZMod p × (I → ZMod q) → ℝ) (u : Fin 4096 → ZMod p) (a : I → ZMod q)
    (b : ZMod q) (L : ℕ) (χ : AddChar (ZMod p) ℂ) :
    fourierCoeff (originalHiddenSpectrum μ u a b L) χ =
      ((∑ w : Fin 4096 → (I → ZMod q), (∏ j, μ (u j,w j))*
        ‖fourierCoeff (fun z => (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ)) χ‖^2):ℝ) := by
  classical
  unfold originalHiddenSpectrum
  rw [fourierCoeff_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro w _
  rw [fourierCoeff_mul,fourierCoeff_correlation_normSq,Complex.ofReal_mul,Complex.normSq_eq_norm_sq]

/-- The row-specific hidden labels may vary arbitrarily across directions.
They contribute positively to one direction-indexed physical observable. -/
theorem actual_hidden_output_modes_visible {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type*} [Fintype I]
    (μ : ZMod p × (I → ZMod q) → ℝ) (np : ∀ x, 0 ≤ μ x)
    (u : Fin 4096 → ZMod p) (a : I → ZMod q) (b : ZMod q) (L : ℕ)
    (w : Fin 4096 → (I → ZMod q)) {η γ : ℝ} (ep : 0 ≤ η) (gp : 0 ≤ γ)
    (marks : ∀ j, η ≤ μ (u j,w j)) (χ : AddChar (ZMod p) ℂ)
    (amp : γ ≤ ‖fourierCoeff (fun z =>
      (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ)) χ‖) :
    η^4096*γ^2 ≤ (fourierCoeff (originalHiddenSpectrum μ u a b L) χ).re := by
  classical
  let W (v : Fin 4096 → (I → ZMod q)) := ∏ j, μ (u j,v j)
  let f (v : Fin 4096 → (I → ZMod q)) := ‖fourierCoeff (fun z =>
    (originalFilteredPhysicalRow μ (zipProbe u v) a b L z:ℂ)) χ‖
  have wp (v : Fin 4096 → (I → ZMod q)) : 0 ≤ W v := prod_nonneg (fun j _ => np _)
  have lower : η^4096 ≤ W w := by
    calc
      _ = ∏ _j : Fin 4096, η := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => ep) (fun j _ => marks j)
  rw [hidden_spectrum_original_fourier,Complex.ofReal_re]
  exact (mul_le_mul lower (pow_le_pow_left₀ gp amp 2) (sq_nonneg γ) (wp w)).trans
    (marked_spectrum_keeps_tuple W f w wp)

end E138Regularity.PhysicalProbeSampling
