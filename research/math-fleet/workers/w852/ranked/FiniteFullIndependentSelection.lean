import RaylessBlockRectangles
import FiniteGraphSelection
import IndependentOrderCopyOnEmbedding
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
      SeparatedColumns G.Adj (fun x => x ∈ S) (fun x => x ∈ T) := by
  classical
  let put : A ⊕ B → V := Sum.elim Subtype.val Subtype.val
  have inj : Function.Injective put := by
    intro x y eq
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext eq)
      | inr y =>
        have same : (x : V) = (y : V) := eq
        exact False.elim (Set.disjoint_left.mp separate x.property (same.symm ▸ y.property))
    | inr x =>
      cases y with
      | inl y =>
        have same : (x : V) = (y : V) := eq
        exact False.elim (Set.disjoint_left.mp separate y.property (same ▸ x.property))
      | inr y => exact congrArg Sum.inr (Subtype.ext eq)
  have nr' : ¬ HasRay (G.comap put) := by
    rintro ⟨f, fi, fe⟩
    exact nr ⟨fun n => put (f n), inj.comp fi, fe⟩
  obtain ⟨S, T, s, t, apart⟩ := rayless_rectangle_between_infinite_sets (G.comap put) nr' a b
  refine ⟨Subtype.val '' S, Subtype.val '' T, s.trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm,
    t.trans_eq (Cardinal.mk_image_eq Subtype.val_injective).symm, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact apart x hx y hy

/-- In a rayless graph every infinite subset has an independent subset of the
same cardinality, by the initial-ordinal partition theorem. -/
theorem full_independent_subset {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A : Set V) (inf : ℵ₀ ≤ #A) :
    ∃ B : Set V, #A ≤ #B ∧ B ⊆ A ∧ G.IsIndepSet B := by
  classical
  let κ := #A
  have card : #(κ.ord.ToType) = #A := by simp [κ]
  let e : κ.ord.ToType ≃ A := (Cardinal.eq.mp card).some
  let put : κ.ord.ToType ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  obtain ⟨f, apart⟩ := independent_order_copy_on_injection κ.ord (at_initial_ordinal κ inf) G nr put
  let sel (x : κ.ord.ToType) : V := put (f x)
  have inj : Function.Injective sel := put.injective.comp f.injective
  have size : #(Set.range sel) = #A := calc
    #(Set.range sel) = #κ.ord.ToType := Cardinal.mk_range_eq _ inj
    _ = #A := card
  refine ⟨Set.range sel, size.ge, ?_, (isIndepSet_iff G).2 ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (e (f x)).property
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ne
    exact apart x y (fun eq => ne (congrArg sel eq))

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
