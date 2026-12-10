import RaylessNatColoring
import PrincipalChromaticObstructions
import LocallyCountableOrdinals

/-! # Countable point colorings of well-orders -/

namespace OrdinalRay

open Set SimpleGraph Ordinal Erdos601

/-- The point partition relation with countably many colors and arbitrary
target order type. The target may be smaller than the ambient well-order. -/
def NatPointPartition (α β : Ordinal.{0}) : Prop :=
  ∀ c : α.ToType → ℕ, ∃ n : ℕ, β ≤ typeLT (c ⁻¹' {n})

/-- Countably colorable graphs detect exactly the point partition
relation. For the reverse implication use the complete multipartite graph
on the fibers of the specified coloring. -/
theorem natPointPartition_iff_countably_colorable (α β : Ordinal.{0}) :
    NatPointPartition α β ↔ ∀ G : SimpleGraph α.ToType,
      Nonempty (G.Coloring ℕ) → β ∈ independentSpectrum G := by
  classical
  constructor
  · rintro points G ⟨c⟩
    obtain ⟨n,le⟩ := points (fun x => c x)
    obtain ⟨S,_,free,full⟩ := independent_subset_of_smaller_type G (c.isIndepSet_colorClass n) le
    exact ⟨S,free,full⟩
  · intro all c
    let G : SimpleGraph α.ToType := (⊤ : SimpleGraph ℕ).comap c
    have colors : Nonempty (G.Coloring ℕ) := ⟨SimpleGraph.Coloring.mk c (fun e => e)⟩
    obtain ⟨S,free,full⟩ := all G colors
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      refine ⟨c x,full ▸ OMA.Erdos601EHM.typeLT_mono_subset (s := S) ?_⟩
      intro y hy
      change c y = c x
      by_contra ne
      exact free hy hx (fun eq => ne (congrArg c eq)) (show G.Adj y x from ne)
    · refine ⟨0,?_⟩
      rw [← full]
      exact OMA.Erdos601EHM.typeLT_mono_subset (fun x hx => (h ⟨x,hx⟩).elim)

/-- A countably indivisible target is realized in every rayless graph on
the ambient ordinal, even when the target is strictly smaller. -/
theorem spectrum_of_natPointPartition {α β : Ordinal.{0}} (points : NatPointPartition α β)
    (G : SimpleGraph α.ToType) (rayless : ¬ HasRay G) : β ∈ independentSpectrum G :=
  (natPointPartition_iff_countably_colorable α β).mp points G (natColoring_of_rayless G rayless)

theorem partition_of_natPointPartition {α : Ordinal.{0}} (points : NatPointPartition α α) :
    HasPathOrIndepSetOfType α := by
  intro G
  by_cases ray : HasRay G
  · exact Or.inl ray
  · exact Or.inr (spectrum_of_natPointPartition points G ray)

/-- In every full suborder of a missing principal type in a rayless
graph, the chromatic cardinal is exactly countably infinite. This gives
both an actual natural-number coloring and failure of each finite palette. -/
theorem principal_counterexample_chromatic_countably_infinite {V : Type} [LinearOrder V]
    [WellFoundedLT V] (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0})
    (absent : ω ^ η ∉ independentSpectrum G) (S : Set V) (full : typeLT S = ω ^ η) :
    Nonempty ((G.induce S).Coloring ℕ) ∧ ∀ n : ℕ, ¬ (G.induce S).Colorable n := by
  refine ⟨natColoring_of_rayless (G.induce S) (rayless_comap G rayless Subtype.val Subtype.val_injective),?_⟩
  intro n c
  exact absent (spectrum_comap_subset G (Subtype.val : S → V) (fun _ _ h => h)
    (principal_copy_of_finite_coloring η full (G.induce S) c))

end OrdinalRay

#print axioms OrdinalRay.natPointPartition_iff_countably_colorable
#print axioms OrdinalRay.spectrum_of_natPointPartition
#print axioms OrdinalRay.partition_of_natPointPartition
#print axioms OrdinalRay.principal_counterexample_chromatic_countably_infinite
