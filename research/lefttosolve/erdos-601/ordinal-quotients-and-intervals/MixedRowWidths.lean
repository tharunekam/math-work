import RowLevelRepresentation
import RowWidthClasses
import FiniteWidthUniversality

/-! # Crossing graphs with both finite and infinite rows -/

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Assign natural-number levels to the finite rows and a different private
level to each infinite row. An infinite row has room for every finite level
in addition to its list of other infinite rows. -/
theorem mixed_row_graph_suffices {I : Type} {V : I → Type} (f : I → Option ℕ)
    (finiteSize : ∀ i k, f i = some k → (k+1 : ℕ) ≤ #(V i))
    (few : ∀ k, {i | f i = some k}.Finite)
    (infinite : ∀ i, f i = none → ℵ₀ ≤ #(V i))
    (bound : ∀ μ, #({j : {i | f i = none} | #(V j.val) = μ} : Set _) ≤ Order.succ μ)
    (H : SimpleGraph I) :
    ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ dependentRowInteraction G = H := by
  classical
  let J := {i | f i = none}
  let w (j : J) := #(V j.val)
  obtain ⟨T,small,all⟩ := (variable_pair_lists_iff w (fun j => infinite j.val j.property)).mpr bound
  let c (i : I) : ℕ ⊕ J := if h : f i = none then Sum.inr ⟨i,h⟩ else Sum.inl ((f i).getD 0)
  let top (j : J) : Set J := {j} ∪ T j
  let s (i : I) : Set (ℕ ⊕ J) := if h : f i = none then
    Set.range Sum.inl ∪ Sum.inr '' top ⟨i,h⟩ else
    Set.range (fun x : Fin ((f i).getD 0 + 1) => Sum.inl x.val)
  have natural (i : I) (k : ℕ) (hi : f i = some k) : c i = Sum.inl k := by simp [c,hi]
  have large (i : I) (hi : f i = none) : c i = Sum.inr (⟨i,hi⟩ : J) := by simp [c,hi]
  have hasFin {i : I} {k t : ℕ} (hi : f i = some k) (ht : t ≤ k) :
      Sum.inl t ∈ s i := by
    simp only [s,hi,reduceCtorEq,↓reduceDIte]
    have hk : (f i).getD 0 = k := by simp [hi]
    exact ⟨⟨t,Nat.lt_succ_of_le (ht.trans_eq hk.symm)⟩,rfl⟩
  have hasNat {i : I} (hi : f i = none) (k : ℕ) : Sum.inl k ∈ s i := by
    simp only [s,hi,↓reduceDIte]
    exact Or.inl ⟨k,rfl⟩
  have hasLarge {i : I} (hi : f i = none) (j : J) (hj : j ∈ top ⟨i,hi⟩) :
      Sum.inr j ∈ s i := by
    simp only [s,hi,↓reduceDIte]
    exact Or.inr ⟨j,hj,rfl⟩
  apply realize_by_row_levels H c s
  · intro i
    cases hi : f i with
    | some k => rw [natural i k hi]; exact hasFin hi le_rfl
    | none => rw [large i hi]; exact hasLarge hi _ (Or.inl rfl)
  · intro l
    cases l with
    | inl k =>
      apply (few k).subset
      intro i h
      change c i = Sum.inl k at h
      cases hi : f i with
      | none => rw [large i hi] at h; contradiction
      | some t =>
        rw [natural i t hi] at h
        exact hi.trans (congrArg some (Sum.inl.inj h))
    | inr j =>
      apply (Set.finite_singleton j.val).subset
      intro i h
      change c i = Sum.inr j at h
      cases hi : f i with
      | some t => rw [natural i t hi] at h; contradiction
      | none => rw [large i hi] at h; exact congrArg Subtype.val (Sum.inr.inj h)
  · intro i
    cases hi : f i with
    | some k =>
      simp only [s,hi,reduceCtorEq,↓reduceDIte]
      apply Cardinal.mk_range_le.trans
      simpa [hi] using finiteSize i k hi
    | none =>
      let j : J := ⟨i,hi⟩
      have inf := infinite i hi
      have single : #({j} : Set J) ≤ #(V i) := by simp; exact Cardinal.one_le_aleph0.trans inf
      have card : #(top j) ≤ #(V i) := (Cardinal.mk_union_le _ _).trans
        (Cardinal.add_le_of_le inf single (small j))
      have nat : #(Set.range (Sum.inl : ℕ → ℕ ⊕ J)) ≤ #(V i) :=
        Cardinal.mk_range_le.trans (by simpa using inf)
      simp only [s,hi,↓reduceDIte]
      exact (Cardinal.mk_union_le _ _).trans
        (Cardinal.add_le_of_le inf nat (Cardinal.mk_image_le.trans card))
  · intro i j edge
    cases hi : f i with
    | some k =>
      cases hj : f j with
      | some n =>
        rw [natural i k hi,natural j n hj]
        exact (le_total n k).elim (fun h => Or.inl (hasFin hi h)) (fun h => Or.inr (hasFin hj h))
      | none => exact Or.inr ((natural i k hi) ▸ hasNat hj k)
    | none =>
      cases hj : f j with
      | some n => exact Or.inl ((natural j n hj) ▸ hasNat hi n)
      | none =>
        let a : J := ⟨i,hi⟩
        let b : J := ⟨j,hj⟩
        rw [large i hi,large j hj]
        exact (all a b (fun h => edge.ne (congrArg Subtype.val h))).elim
          (fun h => Or.inl (hasLarge hi b (Or.inr h))) (fun h => Or.inr (hasLarge hj a (Or.inr h)))

end OrdinalRay

#print axioms OrdinalRay.mixed_row_graph_suffices
