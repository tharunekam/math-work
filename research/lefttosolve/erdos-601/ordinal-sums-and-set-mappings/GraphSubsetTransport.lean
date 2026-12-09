import IndependentOrderCopyOnEmbedding
import FiniteSimultaneousRectangles
import Mathlib.SetTheory.Cardinal.Ordinal

/-! Transport full independent rectangles and independent subsets along embeddings. -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Pull back a rayless graph to the disjoint union of two disjoint sets, then
map a full empty rectangle in the pullback back into the original vertex set. -/
theorem full_rectangle_in_disjoint_sets_of_sum {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A B : Set V) (separate : Disjoint A B)
    (sumRectangle : ∀ H : SimpleGraph (A ⊕ B), ¬ HasRay H →
      ∃ S : Set A, ∃ T : Set B, #A ≤ #S ∧ #B ≤ #T ∧
        ∀ x ∈ S, ∀ y ∈ T, ¬ H.Adj (Sum.inl x) (Sum.inr y)) :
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
  obtain ⟨S, T, s, t, apart⟩ := sumRectangle (G.comap put) nr'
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
theorem full_independent_subset_of_positive_initial {V : Type} (G : SimpleGraph V) (nr : ¬ HasRay G)
    (A : Set V) (positive : Erdos601.HasPathOrIndepSetOfType (#A).ord) :
    ∃ B : Set V, #A ≤ #B ∧ B ⊆ A ∧ G.IsIndepSet B := by
  classical
  let κ := #A
  have card : #(κ.ord.ToType) = #A := by simp [κ]
  let e : κ.ord.ToType ≃ A := (Cardinal.eq.mp card).some
  let put : κ.ord.ToType ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  obtain ⟨f, apart⟩ := independent_order_copy_on_injection κ.ord positive G nr put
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


end OrdinalRay

#print axioms OrdinalRay.full_rectangle_in_disjoint_sets_of_sum
#print axioms OrdinalRay.full_independent_subset_of_positive_initial
