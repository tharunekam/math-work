import RegisteredFiniteFourierCubeSeed
import OriginalFourierCubeIntegrand

namespace OMA.FiniteFourierCubes.Registered
open Finset Complex OMA.PhysicalPolarization
open scoped BigOperators ComplexConjugate

/-- An abstract Fourier character at an original derivative is exactly
the canonical physical integrand indexed by its scalar cyclic frequency. -/
theorem character_eq_physical_integrand {p n : ℕ} [NeZero p]
    (f : ZMod p → ℝ) (h : Fin n → ZMod p) (χ : AddChar (ZMod p) ℂ) :
    fourierCoeff (fun x => (multiDerivative f h x : ℂ)) χ =
      𝔼 x : ZMod p, frequencyIntegrand f (AddChar.zmodAddEquiv.symm χ)
        ZMod.stdAddChar h x := by
  classical
  have phase (x : ZMod p) :
      ZMod.stdAddChar (AddChar.zmodAddEquiv.symm χ * x) = χ x := by
    change (AddChar.zmodAddEquiv (AddChar.zmodAddEquiv.symm χ)) x = χ x
    rw [AddEquiv.apply_symm_apply]
  have full : (univ : Finset (Fin n)).powerset = univ := by ext J; simp
  unfold fourierCoeff
  apply expect_congr rfl
  intro x _
  simp only [frequencyIntegrand, derivativeWeight, full, phase, boolean_derivative_subset_product]
  exact mul_comm _ _

/-- The exact unnormalized empirical nonuniformity hypothesis supplies a
selector into the actual scalar field used by physical frequency charts. -/
theorem registered_scalar_physical_selector {P n M k : ℕ} (ψ : ℕ → Fin 2)
    (hm : 0 < M) :
    let F := empiricalBalance M P ψ
    let α : ℝ := (1 / (4096 * ((k+1 : ℕ) : ℝ)^3 * (2:ℝ)^k))^(2^(n+2):ℕ)
    ¬((∑ x : Fin (P+1), ∑ h : Fin (n+2) → Fin (P+1),
      ∏ J : Finset (Fin (n+2)), F (x + ∑ i ∈ J, h i)) <
        ((P+1 : ℕ) : ℝ)^(n+2+1) * α) →
    ∃ (ξ : (Fin n → ZMod (P+1)) → ZMod (P+1)) (A : Finset (Fin n → ZMod (P+1))),
      α/2 * (Fintype.card (Fin n → ZMod (P+1)) : ℝ) ≤ A.card ∧
      ∀ t ∈ A, α/2 ≤ Complex.normSq (𝔼 x : ZMod (P+1),
        frequencyIntegrand (fun z : ZMod (P+1) => F z) (ξ t) ZMod.stdAddChar t x) := by
  classical
  intro F α bad
  obtain ⟨χ, A, den, heavy⟩ := original_registered_frequency_seed ψ hm bad
  refine ⟨fun t => AddChar.zmodAddEquiv.symm (χ t), A, den, ?_⟩
  intro t ht
  rw [← character_eq_physical_integrand]
  exact heavy t ht

end OMA.FiniteFourierCubes.Registered
