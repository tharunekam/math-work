import FinitePatternPacking
import LimitOrdinalDeletion

/-! # Disjoint obstructions and induced matchings -/

namespace OrdinalRay

open Set Ordinal SimpleGraph

/-- Encoding an edge by its two labelled endpoints makes nonindependence
an instance of a finite-pattern predicate. -/
theorem edge_embedding_iff {I : Type} (G : SimpleGraph I) (U : Set I) :
    (∃ e : Fin 2 ↪ I, G.Adj (e 0) (e 1) ∧ ∀ a, e a ∈ U) ↔ ¬ G.IsIndepSet U := by
  classical
  constructor
  · rintro ⟨e,edge,inside⟩ ind
    exact ind (inside 0) (inside 1) edge.ne edge
  · intro fails
    by_contra none
    apply fails
    intro x hx y hy ne edge
    let f (a : Fin 2) := if a = 0 then x else y
    have inj : Function.Injective f := by
      intro a b eq
      fin_cases a <;> fin_cases b <;> simp_all [f]
    let e : Fin 2 ↪ I := ⟨f,inj⟩
    apply none
    refine ⟨e,?_,?_⟩
    · simpa [e,f] using edge
    · intro a
      fin_cases a <;> simp [e,f,hx,hy]

/-- In a rayless graph, having no finite vertex cover is equivalent to
containing a countably infinite induced matching. -/
theorem induced_matching_iff_no_finite_cover {I : Type} (G : SimpleGraph I) (ray : ¬ HasRay G) :
    (∃ e : ℕ → (Fin 2 ↪ I), (∀ i, G.Adj (e i 0) (e i 1)) ∧
      ∀ i j, i ≠ j → ∀ a b, e i a ≠ e j b ∧ ¬ G.Adj (e i a) (e j b)) ↔
    ¬ ∃ C : Finset I, ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C := by
  classical
  rw [← finite_pattern_packing_iff G ray 1 (fun e => G.Adj (e 0) (e 1))]
  constructor
  · rintro copies ⟨C,cover⟩
    obtain ⟨e,h,miss⟩ := copies C
    exact (cover _ _ h).elim (miss 0) (miss 1)
  · intro no C
    apply (edge_embedding_iff G ((C : Set I)ᶜ)).mpr
    intro ind
    apply no
    refine ⟨C,?_⟩
    intro x y edge
    by_contra neither
    exact ind (fun hx => neither (Or.inl hx)) (fun hy => neither (Or.inr hy)) edge.ne edge

/-- Every full suborder of a rayless counterexample at a limit order type
contains an induced infinite matching. All matching edges and all pairwise
nonedges are in the original graph. -/
theorem induced_matching_in_every_full_suborder {I : Type} [LinearOrder I] [WellFoundedLT I]
    (lim : Order.IsSuccPrelimit (typeLT I)) (G : SimpleGraph I) (ray : ¬ HasRay G)
    (bad : ∀ S : Set I, typeLT S = typeLT I → ¬ G.IsIndepSet S)
    (T : Set I) (full : typeLT T = typeLT I) :
    ∃ e : ℕ → (Fin 2 ↪ I), (∀ i, G.Adj (e i 0) (e i 1) ∧ ∀ a, e i a ∈ T) ∧
      ∀ i j, i ≠ j → ∀ a b, e i a ≠ e j b ∧ ¬ G.Adj (e i a) (e j b) := by
  apply (finite_pattern_packing_iff G ray 1 (fun e => G.Adj (e 0) (e 1) ∧ ∀ a, e a ∈ T)).mp
  intro C
  let U := T \ (C : Set I)
  have ord : typeLT U = typeLT I :=
    (typeLT_delete_finite_of_prelimit T (full ▸ lim) C).trans full
  obtain ⟨e,edge,inside⟩ := (edge_embedding_iff G U).mpr (bad U ord)
  exact ⟨e,⟨edge,fun a => (inside a).1⟩,fun a => (inside a).2⟩

end OrdinalRay

#print axioms OrdinalRay.edge_embedding_iff
#print axioms OrdinalRay.induced_matching_iff_no_finite_cover
#print axioms OrdinalRay.induced_matching_in_every_full_suborder
