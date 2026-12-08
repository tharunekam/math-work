import MarkedChartListToOriginalBox

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators

/-- Original coordinate data required from the positive-density model
construction. Both the fraction of true marked sites and the modeled
frequency are measured on the displayed common-step product cells. -/
structure OriginalChartCertificate (p n B : ℕ) [Fact p.Prime]
    (S : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → ZMod p) (d : ℝ) where
  cellCount : ℕ
  cellsPositive : 0 < cellCount
  alternatives : ℕ
  alternativesPositive : 0 < alternatives
  length : Fin cellCount → ℕ
  lengthPositive : ∀ i, 0 < length i
  retainedWidth : ∀ i, B ≤ length i
  base : Fin cellCount → Fin n → ZMod p
  step : Fin cellCount → ZMod p
  stepNonzero : ∀ i, step i ≠ 0
  fits : ∀ i, (n+1)*(2*length i) ≤ p
  drift : ∀ i, 8*((n+1)*(2*length i))*(step i).val ≤ p
  coefficient : Fin cellCount → Fin alternatives → Finset (Fin n) → ZMod p
  marked : (i : Fin cellCount) → Finset (Fin n → Fin (length i))
  original : ∀ i j, j ∈ marked i →
    (fun t => base i t + step i*((j t).val : ZMod p)) ∈ S
  agreement : ∀ i j, j ∈ marked i →
    let h := fun t => base i t + step i*((j t).val : ZMod p)
    ∃ a : Fin alternatives, physicalFrequency (coefficient i a) h = ξ h
  density : d*(∑ i, (Fintype.card (Fin n → Fin (length i)) : ℝ)) ≤
    ∑ i, ((marked i).card : ℝ)

/-- A certificate on original marks gives a box of the required
length and nonzero common step. Its squared amplitude is the original
marked heaviness times the original marked fraction divided by the
number of model alternatives; translation does not incur any new loss. -/
theorem original_certificate_physical_box {p n B : ℕ} [Fact p.Prime]
    (large : n+1 < p) (f : ZMod p → ℝ) (χ : AddChar (ZMod p) ℂ)
    {S : Finset (Fin n → ZMod p)} {ξ : (Fin n → ZMod p) → ZMod p}
    {d β : ℝ} (β0 : 0 ≤ β)
    (heavy : ∀ t ∈ S, β ≤ Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (ξ t) χ t x))
    (C : OriginalChartCertificate p n B S ξ d) :
    ∃ (L : ℕ) (b : Fin n → ZMod p) (q : ZMod p) (c : Finset (Fin n) → ZMod p),
      B ≤ L ∧ 0 < L ∧ q ≠ 0 ∧ (n+1)*(2*L) ≤ p ∧ 8*((n+1)*(2*L))*q.val ≤ p ∧
      (β*d/(C.alternatives : ℝ) ≤ 𝔼 j : Fin n → Fin L,
        let h := fun k => b k + q*((j k).val : ZMod p)
        Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency c h) χ h x)) ∧
      ∃ P : Finset (Option (Fin n)) → (ZMod p)[X], (∀ U, (P U).natDegree ≤ n+1) ∧
        β*d/(C.alternatives : ℝ) ≤ (4:ℝ)^n *
          (𝔼 t : ZMod p, endpointBoxAverage
            (localizedTwist P f χ q t b (fun j : Fin (2*L) => (j.val : ZMod p)))).re := by
  classical
  letI : NeZero C.cellCount := ⟨C.cellsPositive.ne'⟩
  letI : NeZero C.alternatives := ⟨C.alternativesPositive.ne'⟩
  obtain ⟨i, a, signal, endpoint⟩ := marked_chart_list_to_original_box large C.length
    C.lengthPositive C.base C.step C.coefficient ξ f χ C.marked
    (fun i j hj => heavy _ (C.original i j hj)) C.agreement
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left C.density β0)
  exact ⟨C.length i, C.base i, C.step i, C.coefficient i a, C.retainedWidth i,
    C.lengthPositive i, C.stepNonzero i, C.fits i, C.drift i, signal, endpoint⟩

end E138Regularity.Higher
