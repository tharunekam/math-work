module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

open MeasureTheory Set

namespace Erdos120

def Erdos120For (A : Set ℝ) : Prop := ∃ E : Set ℝ,
  MeasurableSet E ∧ 0 < volume E ∧ ∀ a b : ℝ, a ≠ 0 → ¬ .image (fun x => a * x + b) A ⊆ E



/-- Every positive-measure avoidance witness contains a compact positive-measure witness. -/
theorem compact_subset_of_witness {A E : Set ℝ} (hmeas : MeasurableSet E)
    (hpos : 0 < volume E)
    (havoid : ∀ a b : ℝ, a ≠ 0 → ¬ (fun x => a * x + b) '' A ⊆ E) :
    ∃ K ⊆ E, IsCompact K ∧ 0 < volume K ∧
      ∀ a b : ℝ, a ≠ 0 → ¬ (fun x => a * x + b) '' A ⊆ K := by
  obtain ⟨K, hKE, hK, hKpos⟩ := hmeas.exists_lt_isCompact hpos
  exact ⟨K, hKE, hK, hKpos, fun a b ha hsub => havoid a b ha (hsub.trans hKE)⟩

/-- Nonuniversality for affine copies is unchanged on taking the closure of the pattern. -/
theorem erdos120For_iff_closure (A : Set ℝ) : Erdos120For A ↔ Erdos120For (closure A) := by
  constructor
  · rintro ⟨E, hE, hpos, havoid⟩
    exact ⟨E, hE, hpos, fun a b ha hsub =>
      havoid a b ha ((image_mono subset_closure).trans hsub)⟩
  · rintro ⟨E, hE, hpos, havoid⟩
    obtain ⟨K, _, hK, hKpos, hKavoid⟩ := compact_subset_of_witness hE hpos havoid
    refine ⟨K, hK.isClosed.measurableSet, hKpos, ?_⟩
    intro a b ha hsub
    apply hKavoid a b ha
    have hcont : Continuous (fun x : ℝ => a * x + b) :=
      (continuous_const.mul continuous_id).add continuous_const
    exact image_subset_iff.mpr
      ((hK.isClosed.preimage hcont).closure_subset_iff.mpr (image_subset_iff.mp hsub))

end Erdos120

#print axioms Erdos120.compact_subset_of_witness
#print axioms Erdos120.erdos120For_iff_closure
