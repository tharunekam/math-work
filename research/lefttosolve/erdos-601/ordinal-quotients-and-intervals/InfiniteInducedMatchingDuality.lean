import InducedMatchingObstructions
import UncountableFinitePatternPacking

/-! # Cardinal vertex covers and induced matchings -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- For every infinite κ, a rayless graph has an induced matching of size κ
exactly when every vertex cover has cardinality at least κ. -/
theorem induced_matching_cardinal_iff {I : Type} (G : SimpleGraph I) (ray : ¬ HasRay G)
    (κ : Cardinal.{0}) (infinite : ℵ₀ ≤ κ) :
    (∃ e : κ.ord.ToType → (Fin 2 ↪ I), (∀ i, G.Adj (e i 0) (e i 1)) ∧
      ∀ i j, i ≠ j → ∀ a b, e i a ≠ e j b ∧ ¬ G.Adj (e i a) (e j b)) ↔
    ∀ C : Set I, (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) → κ ≤ #C := by
  classical
  let O := κ.ord.ToType
  have cardO : #O = κ := by simp [O]
  constructor
  · rintro ⟨e,edge,apart⟩ C cover
    have hit (i : O) : ∃ a : Fin 2, e i a ∈ C := by
      rcases cover _ _ (edge i) with left | right
      · exact ⟨0,left⟩
      · exact ⟨1,right⟩
    choose a ha using hit
    let h : O → C := fun i => ⟨e i (a i),ha i⟩
    have inj : Function.Injective h := by
      intro i j eq
      by_contra ne
      exact (apart i j ne (a i) (a j)).1 (congrArg (fun x : C => x.val) eq)
    exact cardO ▸ Cardinal.mk_le_of_injective inj
  · intro lower
    rcases eq_or_lt_of_le infinite with count | unc
    · have no : ¬ ∃ C : Finset I, ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C := by
        rintro ⟨C,h⟩
        exact (Cardinal.lt_aleph0_iff_set_finite.mpr C.finite_toSet).not_ge
          (count.le.trans (lower (C : Set I) h))
      obtain ⟨e,edge,apart⟩ := (induced_matching_iff_no_finite_cover G ray).mpr no
      let b : O ≃ ℕ := (Cardinal.eq.mp (by simpa using cardO.trans count.symm)).some
      exact ⟨fun i => e (b i),fun i => edge _,fun i j ne => apart _ _ (fun h => ne (b.injective h))⟩
    · let P (F : Finset I) := ∃ x ∈ F, ∃ y ∈ F, G.Adj x y
      have free (C : Set I) (small : #C < κ) : ∃ F : Finset I, P F ∧ F.Nonempty ∧ ∀ x ∈ F, x ∉ C := by
        have existsEdge : ∃ x y, G.Adj x y ∧ x ∉ C ∧ y ∉ C := by
          by_contra none
          apply small.not_ge (lower C ?_)
          intro x y edge
          by_contra neither
          exact none ⟨x,y,edge,fun h => neither (Or.inl h),fun h => neither (Or.inr h)⟩
        obtain ⟨x,y,edge,hx,hy⟩ := existsEdge
        refine ⟨{x,y},⟨x,by simp,y,by simp,edge⟩,⟨x,by simp⟩,?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · exact Finset.mem_singleton.mp hz ▸ hy
      obtain ⟨F,good,apart⟩ := (uncountable_finite_pattern_packing_iff G ray κ unc P).mp free
      have each (i : O) : ∃ e : Fin 2 ↪ I, G.Adj (e 0) (e 1) ∧ ∀ a, e a ∈ F i := by
        apply (edge_embedding_iff G (F i : Set I)).mpr
        obtain ⟨x,hx,y,hy,edge⟩ := (good i).1
        exact fun ind => ind hx hy edge.ne edge
      choose e edge inside using each
      exact ⟨e,edge,fun i j ne a b => apart i j ne _ (inside i a) _ (inside j b)⟩

/-- In a rayless graph without a finite vertex cover, a least vertex cover
and an induced matching attain the same infinite cardinality. -/
theorem minimum_cover_equals_induced_matching {I : Type} (G : SimpleGraph I) (ray : ¬ HasRay G)
    (no : ¬ ∃ F : Finset I, ∀ x y, G.Adj x y → x ∈ F ∨ y ∈ F) :
    ∃ C : Set I, (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) ∧ ℵ₀ ≤ #C ∧
      (∀ D : Set I, (∀ x y, G.Adj x y → x ∈ D ∨ y ∈ D) → #C ≤ #D) ∧
      ∃ e : (#C).ord.ToType → (Fin 2 ↪ I), (∀ i, G.Adj (e i 0) (e i 1)) ∧
        ∀ i j, i ≠ j → ∀ a b, e i a ≠ e j b ∧ ¬ G.Adj (e i a) (e j b) := by
  classical
  let covers (C : Set I) := ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C
  let sizes : Set Cardinal.{0} := {κ | ∃ C : Set I, covers C ∧ #C = κ}
  have inhabited : sizes.Nonempty := ⟨_,Set.univ,fun _ _ _ => Or.inl (Set.mem_univ _),rfl⟩
  obtain ⟨κ,hκ,least⟩ := wellFounded_lt.has_min sizes inhabited
  obtain ⟨C,cover,rfl⟩ := hκ
  have large : ℵ₀ ≤ #C := by
    by_contra! finite
    have fin := Cardinal.lt_aleph0_iff_set_finite.mp finite
    exact no ⟨fin.toFinset,fun x y edge => by simpa using cover x y edge⟩
  have lower (D : Set I) (good : covers D) : #C ≤ #D :=
    le_of_not_gt (least _ ⟨D,good,rfl⟩)
  exact ⟨C,cover,large,lower,(induced_matching_cardinal_iff G ray _ large).mpr lower⟩

end OrdinalRay

#print axioms OrdinalRay.induced_matching_cardinal_iff
#print axioms OrdinalRay.minimum_cover_equals_induced_matching
