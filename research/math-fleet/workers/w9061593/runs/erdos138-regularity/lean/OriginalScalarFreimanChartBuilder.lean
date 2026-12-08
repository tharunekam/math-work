import CommonFrequencyDomain
import RegisteredScalarPhysicalSelector
import OriginalChartCertificateToPhysicalBox

namespace E138Regularity.Higher
open Finset Complex OMA.PhysicalPolarization
open scoped BigOperators

def ScalarFrequencyLines {p n : ℕ} [Fact p.Prime]
    (ξ : (Fin (n+1) → ZMod p) → ZMod p) (A : Finset (Fin (n+1) → ZMod p)) : Prop :=
  ∀ (i : Fin (n+1)) (t : Fin n → ZMod p), IsAddFreimanHom 6
    (frequencyFiber (frequencyCoordinate (Equiv.swap 0 i)) A t : Set (ZMod p)) Set.univ
    (fun h => ξ (frequencyCoordinate (Equiv.swap 0 i) (t,h)))

/-- For the *same* physical scalar selector on the *same* original
differentiated function, impose all coordinate Freiman-six relations
simultaneously while keeping the correct direct Fourier-seed density. -/
theorem trim_original_scalar_frequency {p n : ℕ} [Fact p.Prime]
    (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (ξ : (Fin (n+1) → ZMod p) → ZMod p) (A : Finset (Fin (n+1) → ZMod p))
    {α η : ℝ} (ha : 0 < α) (he : 0 < η)
    (mass : α*(Fintype.card (Fin (n+1) → ZMod p) : ℝ) ≤ A.card)
    (heavy : ∀ t ∈ A, η ≤ Complex.normSq
      (𝔼 x : ZMod p, frequencyIntegrand f (ξ t) ZMod.stdAddChar t x)) :
    ∃ T ⊆ A, trimmedMass η α (n+1)*(Fintype.card (Fin (n+1) → ZMod p) : ℝ) ≤ T.card ∧
      ScalarFrequencyLines ξ T ∧ ∀ t ∈ T, η ≤ Complex.normSq
        (𝔼 x : ZMod p, frequencyIntegrand f (ξ t) ZMod.stdAddChar t x) := by
  classical
  let χ (t : Fin (n+1) → ZMod p) : AddChar (ZMod p) ℂ := AddChar.zmodAddEquiv (ξ t)
  let axes := List.ofFn (fun i : Fin (n+1) => Equiv.swap 0 i)
  have freq (t : Fin (n+1) → ZMod p) (ht : t ∈ A) :
      η ≤ Complex.normSq (OMA.AP4Counting.fourierCoeff
        (fun x => (multiDerivative f t x : ℂ)) (χ t)) := by
    change η ≤ Complex.normSq (OMA.FiniteFourierCubes.fourierCoeff
      (fun x => (OMA.FiniteFourierCubes.multiDerivative f t x : ℂ)) (χ t))
    rw [OMA.FiniteFourierCubes.Registered.character_eq_physical_integrand]
    simpa only [χ, AddEquiv.symm_apply_apply] using heavy t ht
  obtain ⟨T, sub, total, lines⟩ := trim_all_tensor_coordinates f hf χ A axes ha he mass freq
  refine ⟨T, sub, ?_, ?_, fun t ht => heavy t (sub ht)⟩
  · simpa only [axes, List.length_ofFn] using total
  · intro i t
    have h := lines (Equiv.swap 0 i) (List.mem_ofFn.mpr ⟨i, rfl⟩) t
    simpa only [χ, AddEquiv.symm_apply_apply] using h

/-- A certificate on a pruned subset uses precisely the same cells,
models and endpoints when regarded as a certificate on the parent set. -/
def enlarge_original_chart {p n B : ℕ} [Fact p.Prime]
    {T A : Finset (Fin n → ZMod p)} {ξ : (Fin n → ZMod p) → ZMod p} {d : ℝ}
    (sub : T ⊆ A) (C : OriginalChartCertificate p n B T ξ d) :
    OriginalChartCertificate p n B A ξ d where
  cellCount := C.cellCount
  cellsPositive := C.cellsPositive
  alternatives := C.alternatives
  alternativesPositive := C.alternativesPositive
  length := C.length
  lengthPositive := C.lengthPositive
  retainedWidth := C.retainedWidth
  base := C.base
  step := C.step
  stepNonzero := C.stepNonzero
  fits := C.fits
  drift := C.drift
  coefficient := C.coefficient
  marked := C.marked
  original := fun i j hj => sub (C.original i j hj)
  agreement := C.agreement
  density := C.density

/-- To discharge the geometric premise of registered_failure_to_physical_box,
it suffices to construct charts for separately Freiman-six selectors on
their authentic trimmed domain. -/
theorem chart_builder_from_separately_freiman {p n B J : ℕ} [Fact p.Prime]
    (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) {α η d : ℝ} (ha : 0 < α) (he : 0 < η)
    (geometry : ∀ (ξ : (Fin (n+1) → ZMod p) → ZMod p) (T : Finset (Fin (n+1) → ZMod p)),
      trimmedMass η α (n+1)*(Fintype.card (Fin (n+1) → ZMod p) : ℝ) ≤ T.card →
      ScalarFrequencyLines ξ T →
      (∀ t ∈ T, η ≤ Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (ξ t) ZMod.stdAddChar t x)) →
      ∃ C : OriginalChartCertificate p (n+1) B T ξ d, C.alternatives ≤ J)
    (ξ : (Fin (n+1) → ZMod p) → ZMod p) (A : Finset (Fin (n+1) → ZMod p))
    (mass : α*(Fintype.card (Fin (n+1) → ZMod p) : ℝ) ≤ A.card)
    (heavy : ∀ t ∈ A, η ≤ Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (ξ t) ZMod.stdAddChar t x)) :
    ∃ C : OriginalChartCertificate p (n+1) B A ξ d, C.alternatives ≤ J := by
  obtain ⟨T, sub, den, lines, kept⟩ := trim_original_scalar_frequency f hf ξ A ha he mass heavy
  obtain ⟨C, cap⟩ := geometry ξ T den lines kept
  exact ⟨enlarge_original_chart sub C, cap⟩

end E138Regularity.Higher
