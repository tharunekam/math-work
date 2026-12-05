import Mathlib

namespace W141

open SimpleGraph

/-- Extend a list of distinct named vertices by precisely the as yet unnamed neighbors of
`c`. The number of old and new neighbors is the full degree. -/
theorem name_new_neighbors {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (c : W) :
    ∃ ys : List W,
      (xs ++ ys).Nodup ∧
      (∀ w, w ∈ ys ↔ G.Adj c w ∧ w ∉ xs) ∧
      (xs.filter (fun w => decide (G.Adj c w))).length + ys.length = G.degree c ∧
      (xs ++ ys).length ≤ Fintype.card W := by
  classical
  let fresh := G.neighborFinset c \ xs.toFinset
  let ys := fresh.toList
  let old := xs.filter (fun w => decide (G.Adj c w))
  have hy (w : W) : w ∈ ys ↔ G.Adj c w ∧ w ∉ xs := by
    simp [ys, fresh, SimpleGraph.mem_neighborFinset]
  have disj (a : W) (ha : a ∈ xs) (b : W) (hb : b ∈ ys) : a ≠ b := by
    rintro rfl
    exact ((hy a).mp hb).2 ha
  have hxy : (xs ++ ys).Nodup := List.nodup_append.mpr ⟨hx, fresh.nodup_toList, disj⟩
  have ho (w : W) : w ∈ old ↔ w ∈ xs ∧ G.Adj c w := by simp [old]
  have hold : old.Nodup := List.Pairwise.filter _ hx
  have hboth : (old ++ ys).Nodup := by
    refine List.nodup_append.mpr ⟨hold, fresh.nodup_toList, ?_⟩
    exact fun a ha => disj a ((ho a).mp ha).1
  have heq : (old ++ ys).toFinset = G.neighborFinset c := by
    ext w
    simp only [List.mem_toFinset, List.mem_append, ho, hy, SimpleGraph.mem_neighborFinset]
    tauto
  have hcount := congrArg Finset.card heq
  rw [List.toFinset_card_of_nodup hboth, List.length_append,
    SimpleGraph.card_neighborFinset_eq_degree] at hcount
  have hbound := Finset.card_le_univ (xs ++ ys).toFinset
  rw [List.toFinset_card_of_nodup hxy] at hbound
  exact ⟨ys, hxy, hy, hcount, hbound⟩

end W141
