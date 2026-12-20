import ConnectedPieceContractions
import UncountableFinitePatternPacking

/-! # Packing connected finite patterns of varying sizes -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Connectedness removes the countable-cardinal exception in the packing
theorem for nonempty finite sets of arbitrarily varying sizes. -/
theorem connected_finite_pattern_packing_iff {V : Type} (G : SimpleGraph V) (ray : ¬ HasRay G)
    (κ : Cardinal.{0}) (inf : ℵ₀ ≤ κ) (P : Finset V → Prop)
    (conn : ∀ F, P F → ∀ x y : (F : Set V), (G.induce (F : Set V)).Reachable x y) :
    (∀ C : Set V, #C < κ → ∃ F : Finset V, P F ∧ F.Nonempty ∧ ∀ x ∈ F, x ∉ C) ↔
      ∃ F : κ.ord.ToType → Finset V, (∀ i, P (F i) ∧ (F i).Nonempty) ∧
        ∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  rcases eq_or_lt_of_le inf with eq | unc
  · subst κ
    let O := (ℵ₀ : Cardinal.{0}).ord.ToType
    have cardO : #O = ℵ₀ := by simp [O]
    constructor
    · intro free
      have fresh (C : Finset V) := free (C : Set V)
        (Cardinal.lt_aleph0_iff_set_finite.mpr C.finite_toSet)
      choose pick good nonempty outside using fresh
      let pool : ℕ → Finset V := Nat.rec ∅ (fun _ C => C ∪ pick C)
      let E (i : ℕ) := pick (pool i)
      have mono : Monotone pool := monotone_nat_of_le_succ (fun _ => Finset.subset_union_left)
      have sep {i j : ℕ} (lt : i < j) {x : V} (hx : x ∈ E i) : x ∉ E j := by
        have member : x ∈ pool (i+1) := Finset.mem_union_right _ hx
        exact fun hy => outside (pool j) x hy (mono (Nat.succ_le_of_lt lt) member)
      have disj (i j : ℕ) (ne : i ≠ j) : Disjoint (E i : Set V) (E j : Set V) := by
        apply Set.disjoint_left.mpr
        intro x hx hy
        rcases lt_or_gt_of_ne ne with lt | gt
        · exact sep lt hx hy
        · exact sep gt hy hx
      obtain ⟨S,size,anti⟩ := full_separated_connected_pieces G ray (fun i => (E i : Set V))
        disj (fun i => conn (E i) (good _))
      let e : O ≃ S := (Cardinal.eq.mp (cardO.trans (by simpa using size.symm))).some
      refine ⟨fun i => E (e i).val,fun i => ⟨good _,nonempty _⟩,?_⟩
      intro i j ij x hx y hy
      have ne : (e i).val ≠ (e j).val := fun h => ij (e.injective (Subtype.ext h))
      exact ⟨fun h => Set.disjoint_left.mp (disj _ _ ne) hx (h ▸ hy),
        anti _ (e i).property _ (e j).property ne _ hx _ hy⟩
    · rintro ⟨F,good,apart⟩ C small
      by_contra no
      have hit (i : O) : ∃ x ∈ F i, x ∈ C := by
        by_contra none
        exact no ⟨F i,(good i).1,(good i).2,fun x hx hc => none ⟨x,hx,hc⟩⟩
      choose x hx hc using hit
      let inc : O → C := fun i => ⟨x i,hc i⟩
      have inj : Function.Injective inc := by
        intro i j h
        by_contra ij
        exact (apart i j ij _ (hx i) _ (hx j)).1 (congrArg (fun z : C => z.val) h)
      exact small.not_ge (cardO ▸ Cardinal.mk_le_of_injective inj)
  · exact uncountable_finite_pattern_packing_iff G ray κ unc P

end OrdinalRay

#print axioms OrdinalRay.connected_finite_pattern_packing_iff
