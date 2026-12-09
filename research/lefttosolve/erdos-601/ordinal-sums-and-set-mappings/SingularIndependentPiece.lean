import RegularCliqueSelection
import SingularCardinalLayers

/-! Independent subsets with small total forbidden neighborhood at singular cardinals. -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

universe u

/-- After removing a small set, one can select any smaller requested size
of independent vertices whose entire union of forbidden sets is still small.
The forbidden sets may be specified independently of the graph. -/
theorem singular_independent_piece {V : Type u} (G : SimpleGraph V)
    (c : Cardinal.{u}) (hc : c.IsSingular) (A : Set V) (large : c ≤ #A)
    (noClique : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j))
    (blocked : V → Set V) (thin : ∀ x ∈ A, #(blocked x) < c)
    (U : Set V) (removed : #U < c) (t : Cardinal.{u}) (request : t < c) :
    ∃ X : Set V, X ⊆ A \ U ∧ t ≤ #X ∧ G.IsIndepSet X ∧ #(⋃ x : X, blocked x.val) < c := by
  classical
  have uncountable : ℵ₀ < c := hc.aleph0_le.lt_of_ne (by
    intro h
    subst c
    exact Cardinal.not_isSingular_aleph0 hc)
  let goalCard := Order.succ (max t ℵ₀)
  have regular : goalCard.IsRegular := Cardinal.isRegular_succ (le_max_right t ℵ₀)
  have below : goalCard < c := hc.isSuccLimit.succ_lt (max_lt request uncountable)
  have large' := large_after_deletion c hc.aleph0_le A U large removed
  obtain ⟨D, B, smallD, sub, largeB, bound⟩ := bounded_degree_layer c goalCard hc below
    (A \ U) large' (fun x => #(blocked x)) (fun x hx => thin x hx.1)
  let P := G.induce B
  have noClique' : ¬ ∃ f : ℕ → B, Function.Injective f ∧ ∀ i j, i < j → P.Adj (f i) (f j) := by
    rintro ⟨f, inject, edges⟩
    exact noClique ⟨fun n => (f n).val, Subtype.val_injective.comp inject, edges⟩
  obtain ⟨f, inject, apart⟩ := regular_independent_or_clique P goalCard regular largeB noClique'
  let g (i : goalCard.ord.ToType) : V := (f i).val
  have inj : Function.Injective g := Subtype.val_injective.comp inject
  let X := Set.range g
  have cardX : #X = goalCard := by
    rw [show X = Set.range g from rfl, Cardinal.mk_range_eq g inj, Cardinal.mk_toType, Cardinal.card_ord]
  have inB : X ⊆ B := by
    rintro x ⟨i,rfl⟩
    exact (f i).property
  refine ⟨X, inB.trans sub, ?_, ?_, ?_⟩
  · rw [cardX]
    exact (le_max_left t ℵ₀).trans (Order.le_succ _)
  · apply (isIndepSet_iff G).2
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne edge
    rcases lt_trichotomy i j with less | same | greater
    · exact apart _ _ less edge
    · exact ne (congrArg g same)
    · exact apart _ _ greater edge.symm
  · have bound' : (⨆ x : X, #(blocked x.val)) ≤ D := ciSup_le' (fun x => bound x (inB x.property))
    exact (Cardinal.mk_iUnion_le (fun x : X => blocked x.val)).trans_lt
      (Cardinal.mul_lt_of_lt hc.aleph0_le (cardX.le.trans_lt below) (bound'.trans_lt smallD))

end OrdinalRay

#print axioms OrdinalRay.singular_independent_piece
