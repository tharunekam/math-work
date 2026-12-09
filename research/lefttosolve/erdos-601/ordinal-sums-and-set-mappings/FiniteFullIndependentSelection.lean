import RaylessBlockRectangles
import FiniteGraphSelection
import GraphSubsetTransport
import InitialOrdinal

/-! Simultaneous full-size independent selections in finitely many disjoint infinite sets. -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Pull back a rayless graph to the disjoint union of two disjoint sets, then
map a full empty rectangle in the pullback back into the original vertex set. -/
theorem full_rectangle_in_disjoint_sets {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A B : Set V) (separate : Disjoint A B) (a : ℵ₀ ≤ #A) (b : ℵ₀ ≤ #B) :
    ∃ S T : Set V, #A ≤ #S ∧ #B ≤ #T ∧ S ⊆ A ∧ T ⊆ B ∧
      SeparatedColumns G.Adj (fun x => x ∈ S) (fun x => x ∈ T) :=
  full_rectangle_in_disjoint_sets_of_sum G nr A B separate
    (fun H noRay => rayless_rectangle_between_infinite_sets H noRay a b)

/-- In a rayless graph every infinite subset has an independent subset of the
same cardinality, by the initial-ordinal partition theorem. -/
theorem full_independent_subset {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A : Set V) (inf : ℵ₀ ≤ #A) :
    ∃ B : Set V, #A ≤ #B ∧ B ⊆ A ∧ G.IsIndepSet B :=
  full_independent_subset_of_positive_initial G nr A (at_initial_ordinal (#A) inf)

/-- A finite family of disjoint infinite sets in a rayless graph has a single
independent set meeting each original set in its full cardinality. The sets
may have different sizes, including singular cardinals of countable cofinality. -/
theorem full_independent_selection_in_finite_family {I V : Type} [Fintype I]
    (G : SimpleGraph V) (nr : ¬ HasRay G) (D : I → Set V)
    (dis : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (inf : ∀ i, ℵ₀ ≤ #(D i)) :
    ∃ P : Set V, G.IsIndepSet P ∧ ∀ i, #(D i) ≤ #(P ∩ D i : Set V) :=
  full_independent_selection_from_rectangles G D dis inf
    (full_rectangle_in_disjoint_sets G nr) (full_independent_subset G nr)

end OrdinalRay

#print axioms OrdinalRay.full_rectangle_in_disjoint_sets
#print axioms OrdinalRay.full_independent_subset
#print axioms OrdinalRay.full_independent_selection_in_finite_family
