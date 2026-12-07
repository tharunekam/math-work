import WilsonFieldGrowth
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace W9061591.MaxwellSectors
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open YangMills
open scoped BigOperators Cardinal

theorem reconstructed_label_generators {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hr : T.Reconstructed) : ∃ s : Set T.labels.carrier, s.Countable ∧ Submodule.span ℂ s = ⊤ := by
  classical
  let I := (d : ℕ) × Fin (Module.finrank ℂ (T.Field d))
  let b (d : ℕ) := Module.finBasis ℂ (T.Field d)
  let x : I → T.labels.carrier := fun p => T.toLabel p.1 (b p.1 p.2)
  refine ⟨Set.range x,Set.countable_range x,?_⟩
  apply top_unique
  intro y _
  obtain ⟨⟨d,v⟩,rfl⟩ := hr.covers y
  change T.toLabel d v ∈ Submodule.span ℂ (Set.range x)
  rw [← (b d).sum_repr v,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d,i⟩,rfl⟩)

theorem reconstructed_label_rank {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hg : g.IsSimple) (hc : HasCurvatureFieldContent T) (hr : T.Reconstructed) :
    Module.rank ℂ T.labels.carrier = Cardinal.aleph0 := by
  obtain ⟨s,hs,span⟩ := reconstructed_label_generators T hr
  apply le_antisymm
  · have h : Module.rank ℂ (Submodule.span ℂ s) ≤ Cardinal.mk s := rank_span_le s
    rw [span,rank_top] at h
    exact h.trans (Cardinal.le_aleph0_iff_set_countable.mpr hs)
  · apply le_of_not_gt
    intro small
    exact reconstructed_labels_infinite T hg hc hr (Module.rank_lt_aleph0_iff.mp small)

end W9061591.MaxwellSectors
