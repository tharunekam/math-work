import RegisteredScalarPhysicalSelector
import OriginalChartCertificateToPhysicalBox

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization OMA.FiniteFourierCubes.Registered
open scoped BigOperators

/-- The precise registered failure implies an original endpoint box as
soon as the quantitative chart construction supplies its original marked
certificate. Its loss parameters and its minimum width are explicit. -/
theorem registered_failure_to_physical_box {P n M k B J : ℕ} [Fact (P+1).Prime]
    (large : n+1 < P+1) (ψ : ℕ → Fin 2) (hm : 0 < M) (d : ℝ) (d0 : 0 ≤ d) :
    let F := empiricalBalance M P ψ
    let α : ℝ := (1 / (4096*((k+1 : ℕ) : ℝ)^3*(2:ℝ)^k))^(2^(n+2) : ℕ)
    ¬((∑ x : Fin (P+1), ∑ h : Fin (n+2) → Fin (P+1),
      ∏ A : Finset (Fin (n+2)), F (x+∑ i ∈ A, h i)) <
      ((P+1 : ℕ) : ℝ)^(n+2+1)*α) →
    (∀ (ξ : (Fin n → ZMod (P+1)) → ZMod (P+1)) (S : Finset (Fin n → ZMod (P+1))),
      α/2*(Fintype.card (Fin n → ZMod (P+1)) : ℝ) ≤ S.card →
      (∀ t ∈ S, α/2 ≤ Complex.normSq (𝔼 x : ZMod (P+1),
        frequencyIntegrand (fun z : ZMod (P+1) => F z) (ξ t) ZMod.stdAddChar t x)) →
      ∃ C : OriginalChartCertificate (P+1) n B S ξ d, C.alternatives ≤ J) →
    ∃ (L : ℕ) (b : Fin n → ZMod (P+1)) (q : ZMod (P+1))
        (c : Finset (Fin n) → ZMod (P+1)),
      B ≤ L ∧ 0 < L ∧ q ≠ 0 ∧ (n+1)*(2*L) ≤ P+1 ∧ 8*((n+1)*(2*L))*q.val ≤ P+1 ∧
      ((α/2)*d/(J:ℝ) ≤ 𝔼 j : Fin n → Fin L,
        let h := fun u => b u+q*((j u).val : ZMod (P+1))
        Complex.normSq (𝔼 x : ZMod (P+1), frequencyIntegrand
          (fun z : ZMod (P+1) => F z) (physicalFrequency c h) ZMod.stdAddChar h x)) ∧
      ∃ U : Finset (Option (Fin n)) → (ZMod (P+1))[X],
        (∀ H, (U H).natDegree ≤ n+1) ∧ (α/2)*d/(J:ℝ) ≤ (4:ℝ)^n *
          (𝔼 t : ZMod (P+1), endpointBoxAverage (localizedTwist U
            (fun z : ZMod (P+1) => F z) ZMod.stdAddChar q t b
            (fun j : Fin (2*L) => (j.val : ZMod (P+1))))).re := by
  classical
  intro F α failed build
  obtain ⟨ξ, S, den, heavy⟩ := registered_scalar_physical_selector ψ hm failed
  obtain ⟨C, capacity⟩ := build ξ S den heavy
  have half : 0 ≤ α/2 := by dsimp [α]; positivity
  have loss : (α/2)*d/(J:ℝ) ≤ (α/2)*d/(C.alternatives:ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg half d0)
      (by exact_mod_cast C.alternativesPositive) (by exact_mod_cast capacity)
  obtain ⟨L, b, q, c, width, pos, nz, fits, drift, signal, U, degree, endpoint⟩ :=
    original_certificate_physical_box large (fun z : ZMod (P+1) => F z)
      ZMod.stdAddChar half heavy C
  exact ⟨L, b, q, c, width, pos, nz, fits, drift, loss.trans signal, U, degree, loss.trans endpoint⟩

end E138Regularity.Higher
