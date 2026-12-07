import FiniteFullIndependentSelection
import InitialOrderCopyInSubset
import OrdinalCopyTransport

/-! Finite presentations by infinite initial ordinals.  The carrier can use
any concrete encoding; a presentation records how to assemble order copies. -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

/-- A finite collection of disjoint initial-ordinal blocks. If a set contains
an order copy inside every block, it contains an order copy of the entire order. -/
structure FiniteInitialPresentation (X : Type) (r : X → X → Prop) where
  Idx : Type
  finite : Fintype Idx
  size : Idx → Cardinal.{0}
  infinite : ∀ i, ℵ₀ ≤ size i
  put : ∀ i, (size i).ord.ToType ↪ X
  disjoint : ∀ i j, i ≠ j → Disjoint (range (put i)) (range (put j))
  assemble : ∀ P : Set X, (∀ i,
    ∃ f : (fun x y : (size i).ord.ToType => x < y) ↪r (fun x y : (size i).ord.ToType => x < y),
      ∀ x, put i (f x) ∈ P) → ∃ f : r ↪r r, ∀ x, f x ∈ P

/-- Every order with such a presentation satisfies the registered ray partition relation. -/
theorem at_finite_initial_presentation {X : Type} {r : X → X → Prop} [IsWellOrder X r]
    (model : FiniteInitialPresentation X r) :
    Erdos601.HasPathOrIndepSetOfType (Ordinal.type r) := by
  classical
  letI : Fintype model.Idx := model.finite
  let D (i : model.Idx) : Set X := range (model.put i)
  have card (i : model.Idx) : #(D i) = model.size i := by
    calc
      #(D i) = #((model.size i).ord.ToType) := by
        exact Cardinal.mk_range_eq _ (model.put i).injective
      _ = _ := by simp
  apply ordinal_of_full_copy r _ rfl
  intro G nr
  obtain ⟨P, indep, full⟩ := full_independent_selection_in_finite_family G nr D
    model.disjoint (fun i => (model.infinite i).trans_eq (card i).symm)
  refine ⟨P, indep, model.assemble P ?_⟩
  intro i
  let A := model.put i ⁻¹' P
  have eqImage : model.put i '' A = P ∩ D i := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,⟨x,rfl⟩⟩
    · rintro ⟨hy,⟨x,rfl⟩⟩
      exact ⟨x,hy,rfl⟩
  have bound : model.size i ≤ #A := calc
    model.size i = #(D i) := (card i).symm
    _ ≤ #(P ∩ D i) := full i
    _ = #(model.put i '' A) := by rw [eqImage]
    _ = #A := Cardinal.mk_image_eq (model.put i).injective
  exact initial_order_copy_in_full_set (model.size i) A bound

/-- A single infinite initial ordinal has a one-block presentation. -/
noncomputable def singleton_initial_presentation (κ : Cardinal.{0}) (h : ℵ₀ ≤ κ) :
    FiniteInitialPresentation κ.ord.ToType (fun x y => x < y) where
  Idx := Unit
  finite := inferInstance
  size := fun _ => κ
  infinite := fun _ => h
  put := fun _ => Function.Embedding.refl _
  disjoint := fun i j ne => False.elim (ne (Subsingleton.elim i j))
  assemble := fun _ parts => parts ()

end OrdinalRay

#print axioms OrdinalRay.at_finite_initial_presentation
#print axioms OrdinalRay.singleton_initial_presentation
