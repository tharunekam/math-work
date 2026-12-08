import Hitting

namespace Erdős142.Hitting

/-- Select a family of pairwise disjoint constraints in the same order as the
physical search. Sites already used by an earlier member cannot appear again. -/
def packing (used : List Nat) : Rows → Rows
  | [] => []
  | edge :: rows =>
    if edge.all (fun j => !used.contains j) then
      edge :: packing (edge ++ used) rows
    else
      packing used rows

theorem packing_mem {edge : List Nat} {rows : Rows} {used : List Nat}
    (inPack : edge ∈ packing used rows) :
    edge ∈ rows ∧ ∀ j ∈ edge, j ∉ used := by
  induction rows generalizing used with
  | nil => simp [packing] at inPack
  | cons first rest ih =>
    simp only [packing] at inPack
    split at inPack
    next eligible =>
      rcases List.mem_cons.mp inPack with same | tail
      · subst edge
        refine ⟨List.mem_cons_self, ?_⟩
        intro j hj
        have avoids := List.all_eq_true.mp eligible j hj
        simpa using avoids
      · obtain ⟨inside, separate⟩ := ih tail
        exact ⟨List.mem_cons_of_mem first inside, fun j hj hu =>
          separate j hj (List.mem_append_right first hu)⟩
    next =>
      obtain ⟨inside, separate⟩ := ih inPack
      exact ⟨List.mem_cons_of_mem first inside, separate⟩

/-- Every absent site can hit at most one retained constraint. This justifies
closing the branch when the greedy packing exceeds the deletion budget. -/
theorem packing_length_le {rows : Rows} {used removed : List Nat}
    (holds : Hits removed (packing used rows)) :
    (packing used rows).length ≤ removed.length := by
  induction rows generalizing used removed with
  | nil => simp [packing]
  | cons first rest ih =>
    simp only [packing] at holds ⊢
    cases eligible : first.all (fun j => !used.contains j) with
    | true =>
      simp only [eligible, if_true] at holds ⊢
      obtain ⟨v, inFirst, deleted⟩ := holds first List.mem_cons_self
      have tail : Hits (removed.erase v) (packing (first ++ used) rest) := by
        intro e he
        obtain ⟨w, inEdge, willDelete⟩ := holds e (List.mem_cons_of_mem first he)
        have different : w ≠ v := by
          intro same
          subst w
          exact (packing_mem he).2 v inEdge (List.mem_append_left used inFirst)
        exact ⟨w, inEdge, (List.mem_erase_of_ne different).mpr willDelete⟩
      have shorter := ih tail
      rw [List.length_erase_of_mem deleted] at shorter
      have positive : 0 < removed.length := List.length_pos_of_mem deleted
      simp only [List.length_cons]
      omega
    | false =>
      have disabled : (false : Bool) ≠ true := by decide
      simp only [eligible, if_neg disabled] at holds ⊢
      exact ih holds

theorem packing_cutoff {rows : Rows} {used removed : List Nat} {budget : Nat}
    (exceeds : budget < (packing used rows).length) (within : removed.length ≤ budget)
    (holds : Hits removed rows) : False := by
  have hits : Hits removed (packing used rows) := fun e he => holds e (packing_mem he).1
  have bound := packing_length_le hits
  omega

example : (packing [] [[1,2],[1,3],[4,5]]).length = 2 := by decide +kernel

end Erdős142.Hitting
