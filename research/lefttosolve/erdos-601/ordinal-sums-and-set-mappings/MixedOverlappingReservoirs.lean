import FiniteColorObservations
import FiniteFullIndependentSelection

/-! Simultaneous full-cardinality independent selection for finitely many overlapping sets. -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- In a rayless graph, one independent set preserves the cardinality of every
infinite union of colors of any prescribed finite coloring. -/
theorem rayless_preserves_finite_color_observations {V L : Type} [Finite L]
    (G : SimpleGraph V) (nr : ¬ HasRay G) (c : V → L) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ T : Set L, ℵ₀ ≤ #(c ⁻¹' T) →
      #(c ⁻¹' T) ≤ #(S ∩ c ⁻¹' T : Set V) :=
  preserve_finite_color_observations G.IsIndepSet
    (fun _ _ D => full_independent_selection_in_finite_family G nr D) c

/-- One independent set simultaneously preserves each infinite size in a finite
family of arbitrary vertex sets. The sets may overlap and their sizes may differ. -/
theorem independent_full_size_in_finite_overlapping_family {V I : Type} [Finite I]
    (G : SimpleGraph V) (nr : ¬ HasRay G) (A : I → Set V) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, ℵ₀ ≤ #(A i) → #(A i) ≤ #(S ∩ A i : Set V) :=
  preserve_overlapping_finite_family G.IsIndepSet
    (fun _ _ D => full_independent_selection_in_finite_family G nr D) A

end OrdinalRay

#print axioms OrdinalRay.rayless_preserves_finite_color_observations
#print axioms OrdinalRay.independent_full_size_in_finite_overlapping_family
