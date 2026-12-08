import RegisteredScalarPhysicalSelector
import OriginalRealPhysicalMean

namespace E138Regularity.Higher
open Finset Complex OMA.FiniteFourierCubes.Registered OMA.PhysicalPolarization
open scoped BigOperators

/-- Real reflected cube energy gives genuine marked scalar frequencies
without using any lower inverse theorem. The positivity follows from the
actual fourth Fourier moment of the original differentiated function. -/
theorem reflected_energy_to_scalar_marks {p : ℕ} [NeZero p] (m : ℕ)
    (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) {α : ℝ} (α0 : 0 ≤ α)
    (energy : α ≤ ‖𝔼 x : ZMod p, 𝔼 h : Fin (m+2) → ZMod p,
      physicalCubeProduct (fun (_ : Fin (m+2) → Bool) t => (f t : ℂ)) x h‖) :
    ∃ (ξ : (Fin m → ZMod p) → ZMod p) (A : Finset (Fin m → ZMod p)),
      α/2*(Fintype.card (Fin m → ZMod p) : ℝ) ≤ A.card ∧
      ∀ t ∈ A, α/2 ≤ Complex.normSq (𝔼 x : ZMod p,
        frequencyIntegrand f (ξ t) ZMod.stdAddChar t x) := by
  classical
  have nonneg : 0 ≤ 𝔼 x : ZMod p, 𝔼 h : Fin (m+2) → ZMod p,
      ∏ w : Fin (m+2) → Bool, f (x+∑ i, if w i then h i else 0) := by
    rw [OMA.FiniteFourierCubes.cube_fourier_fourth_moment]
    exact expect_nonneg (fun t _ => sum_nonneg (fun χ _ => sq_nonneg _))
  rw [real_physical_mean, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonneg] at energy
  obtain ⟨χ, A, mass, heavy⟩ := OMA.FiniteFourierCubes.cube_direct_frequency_seed m f hf α0 energy
  refine ⟨fun t => AddChar.zmodAddEquiv.symm (χ t), A, mass, ?_⟩
  intro t ht
  rw [← character_eq_physical_integrand]
  exact heavy t ht

end E138Regularity.Higher
