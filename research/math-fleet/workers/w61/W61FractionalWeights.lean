import W61FractionalCompact

/-! Finite fractional covers in weighted-sum and probability form. -/

namespace W61FractionalCompact
open MeasureTheory Set
open scoped ENNReal

variable {V : Type*}

/-- Normalized finite fractional covers, in finite weighted-sum notation. -/
def NormalizedCover (G : SimpleGraph V) (ε : ℝ≥0∞) : Prop :=
  ∀ F : Finset V, ∃ n : ℕ, ∃ w : Fin n → ℝ≥0∞, ∃ A : Fin n → Finset V,
    (∑ i, w i) = 1 ∧
    (∀ i, A i ⊆ F) ∧
    (∀ i u, u ∈ A i → ∀ v, v ∈ A i → ¬ G.Adj u v) ∧
    ∀ v ∈ F, ε ≤ ∑ i, ({j | v ∈ A j} : Set (Fin n)).indicator w i

theorem finiteMarginals_iff_normalizedCover (G : SimpleGraph V) (ε : ℝ≥0∞) :
    FiniteMarginals G ε ↔ NormalizedCover G ε := by
  classical
  constructor
  · intro h F
    obtain ⟨n, p, A, sub, ind, mass⟩ := h F
    refine ⟨n, (p : Fin n → ℝ≥0∞), A, ?_, sub, ind, ?_⟩
    · simpa only [tsum_fintype] using p.tsum_coe
    · intro v hv
      simpa only [PMF.toMeasure_apply_fintype] using mass v hv
  · intro h F
    obtain ⟨n, w, A, sum_one, sub, ind, mass⟩ := h F
    refine ⟨n, PMF.ofFintype w sum_one, A, sub, ind, ?_⟩
    intro v hv
    rw [PMF.toMeasure_apply_fintype]
    exact mass v hv


end W61FractionalCompact
