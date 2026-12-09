import PhysicalCatalogueTransport
import PaletteCompression
import PaletteRefinement
import SixCatalogueSupport
import SixObserverCatalogue

namespace Erdos132.SixCataloguePhysical

open Erdos132.PlanarGram Erdos132.PatternRestriction
open Erdos132.PhysicalCatalogueTransport Erdos132.FiveSpokeEncoding
open Erdos132.SixCatalogueSupport Erdos132.SixObserverCatalogue

def CoversAmbient (ambient : Finset Plane) : Prop :=
  ∀ pattern : Colouring 6 6, Contains ambient pattern → Classified pattern

theorem covers_subset {small ambient : Finset Plane}
    (subset : small ⊆ ambient) (covered : CoversAmbient ambient) : CoversAmbient small := by
  intro pattern actual
  exact covered pattern (monotone subset actual)

private theorem upper_edge_or_spoke : ∀ i j : Fin 6, i < j →
    (∃ edge : Fin 10, i = (edgeLeft edge).castSucc ∧ j = (edgeRight edge).castSucc) ∨
      (∃ spoke : Fin 5, i = spoke.castSucc ∧ j = 5) := by decide +kernel

private theorem old_order : ∀ edge : Fin 10,
    (edgeLeft edge).castSucc < (edgeRight edge).castSucc := by decide +kernel

private theorem observer_order : ∀ spoke : Fin 5, spoke.castSucc < (5 : Fin 6) := by
  decide +kernel

theorem missing_of_not_full (frame : Frame) (target : Colouring 6 7)
    (old_edges : ∀ edge, label target (edgeLeft edge).castSucc
      (edgeRight edge).castSucc = frame edge)
    (not_full : ¬ UsesAll frame (fun i => label target i.castSucc 5)) :
    ∃ omitted : Fin 7, ∀ i j, i < j → target i j ≠ omitted := by
  classical
  change ¬ ∀ colour : Fin 7, (∃ edge : Fin 10, frame edge = colour) ∨
    (∃ spoke : Fin 5, label target spoke.castSucc 5 = colour) at not_full
  obtain ⟨omitted, absent⟩ := not_forall.mp not_full
  refine ⟨omitted, ?_⟩
  intro i j ordered equal
  rcases upper_edge_or_spoke i j ordered with ⟨edge, rfl, rfl⟩ | ⟨spoke, rfl, rfl⟩
  · have edge_equal : frame edge = omitted := by
      rw [← old_edges edge]
      simpa only [label, min_eq_left (old_order edge).le,
        max_eq_right (old_order edge).le] using equal
    exact absent (Or.inl ⟨edge, edge_equal⟩)
  · have spoke_equal : label target spoke.castSucc 5 = omitted := by
      simpa only [label, min_eq_left (observer_order spoke).le,
        max_eq_right (observer_order spoke).le] using equal
    exact absent (Or.inr ⟨spoke, spoke_equal⟩)

/-- Ambient six-site catalogue coverage supplies the local alternative required by the masks. -/
theorem local_covered (ambient : Finset Plane) (covered : CoversAmbient ambient)
    (frame : Frame) (target : Colouring 6 7) (actual : Contains ambient target)
    (old_edges : ∀ edge, label target (edgeLeft edge).castSucc
      (edgeRight edge).castSucc = frame edge) :
    UsesAll frame (fun i => label target i.castSucc 5) ∨ Classified target := by
  classical
  by_cases full : UsesAll frame (fun i => label target i.castSucc 5)
  · exact Or.inl full
  · obtain ⟨omitted, missing⟩ := missing_of_not_full frame target old_edges full
    obtain ⟨p, x, distinct_sites, distinct_values, inside, measured⟩ := actual
    obtain ⟨compressed, values, distinct_compressed, compressed_measured, _⟩ :=
      PaletteCompression.exists_compression (by decide) target omitted missing
        p x distinct_values measured
    have compressed_actual : Contains ambient compressed :=
      ⟨p, values, distinct_sites, distinct_compressed, inside, compressed_measured⟩
    obtain ⟨index, ⟨classified⟩⟩ := covered compressed compressed_actual
    obtain ⟨refinement, _⟩ := PaletteRefinement.exists_embedding compressed target (by decide)
      p values x distinct_compressed distinct_values compressed_measured measured
    exact Or.inr ⟨index, ⟨refinement.comp classified⟩⟩

end Erdos132.SixCataloguePhysical

#print axioms Erdos132.SixCataloguePhysical.covers_subset
#print axioms Erdos132.SixCataloguePhysical.missing_of_not_full
#print axioms Erdos132.SixCataloguePhysical.local_covered
