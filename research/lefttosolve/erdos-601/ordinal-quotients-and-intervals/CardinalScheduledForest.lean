import RegularCardinalDegreeCore

/-! # Embedding scheduled forests into degree layers -/

namespace OrdinalRay

open Set SimpleGraph Ordinal Cardinal
open scoped Cardinal

/-- Transfinite greedy embedding of a scheduled forest into degree
layers at an arbitrary infinite cardinal. The forbidden set and the
predecessors of each scheduled vertex have size strictly below κ. -/
theorem embed_scheduled_forest_cardinal_layers {I V : Type} [LinearOrder I] [WellFoundedLT I]
    {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (prior : ∀ i : I, #(Set.Iio i) < κ) (G : SimpleGraph V)
    (parent : I → Option I) (remaining : I → ℕ)
    (earlier : ∀ i j, parent i = some j → j < i)
    (height : ∀ i j, parent i = some j → remaining j = remaining i + 1)
    (roots : ∀ i, parent i = none → κ ≤ #(cardinalDegreeLayers κ G (remaining i)))
    (D : Set V) (forbid : #D < κ) :
    ∃ f : I → V, Function.Injective f ∧
      (∀ i, f i ∈ cardinalDegreeLayers κ G (remaining i) ∧ f i ∉ D) ∧
      ∀ i j, parent i = some j → G.Adj (f j) (f i) := by
  classical
  let T (i : I) := cardinalDegreeLayers κ G (remaining i)
  have available (i : I) (prev : ∀ j, j < i → T j) :
      ∃ v : T i, v.val ∉ D ∧ (∀ j (h : j < i), v.val ≠ (prev j h).val) ∧
        ∀ j (eq : parent i = some j), G.Adj (prev j (earlier i j eq)).val v.val := by
    let earlierValues := Set.range (fun j : Set.Iio i => (prev j.val j.property).val)
    let F := D ∪ earlierValues
    have smallPrev : #earlierValues < κ := Cardinal.mk_range_le.trans_lt (prior i)
    have smallF : #F < κ := (Cardinal.mk_union_le D earlierValues).trans_lt
      (Cardinal.add_lt_of_lt infinite forbid smallPrev)
    have avoid (x : V) (hx : x ∉ F) : x ∉ D ∧ ∀ j (h : j < i), x ≠ (prev j h).val :=
      ⟨fun hd => hx (Or.inl hd), fun j h eq => hx (Or.inr ⟨⟨j,h⟩,eq.symm⟩)⟩
    have casesParent : parent i = none ∨ ∃ j, parent i = some j := by
      cases h : parent i with
      | none => exact Or.inl rfl
      | some j => exact Or.inr ⟨j,rfl⟩
    rcases casesParent with par | ⟨j,par⟩
    ·
      obtain ⟨x, hx, fresh⟩ := Set.not_subset.mp (fun sub => smallF.not_ge ((roots i par).trans (Cardinal.mk_le_mk_of_subset sub)))
      exact ⟨⟨x,hx⟩, (avoid x fresh).1, (avoid x fresh).2,
        fun j eq => by simp [par] at eq⟩
    · have live : (prev j (earlier i j par)).val ∈ cardinalDegreeLayers κ G (remaining i + 1) :=
        (height i j par) ▸ (prev j (earlier i j par)).property
      obtain ⟨x,hx,edge,fresh⟩ := fresh_neighbor_in_cardinal_layer G (remaining i) live F smallF
      refine ⟨⟨x,hx⟩,(avoid x fresh).1,(avoid x fresh).2,?_⟩
      intro k eq
      cases Option.some.inj (par.symm.trans eq)
      exact edge
  let select (i : I) (prev : ∀ j, j < i → T j) := (available i prev).choose
  let f : ∀ i, T i := wellFounded_lt.fix select
  have spec (i : I) : (f i).val ∉ D ∧ (∀ j, j < i → (f i).val ≠ (f j).val) ∧
      ∀ j, parent i = some j → G.Adj (f j).val (f i).val := by
    let P (x : T i) := x.val ∉ D ∧ (∀ j, j < i → x.val ≠ (f j).val) ∧
      ∀ j, parent i = some j → G.Adj (f j).val x.val
    change P (f i)
    have eq : f i = select i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    exact (congrArg P eq).mpr (available i (fun j _ => f j)).choose_spec
  refine ⟨fun i => (f i).val,?_,fun i => ⟨(f i).property,(spec i).1⟩,fun i => (spec i).2.2⟩
  intro i j eq
  rcases lt_trichotomy i j with lt | same | gt
  · exact ((spec j).2.1 i lt eq.symm).elim
  · exact same
  · exact ((spec i).2.1 j gt eq).elim

end OrdinalRay

#print axioms OrdinalRay.embed_scheduled_forest_cardinal_layers
