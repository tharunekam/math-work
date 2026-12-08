module
prelude
public import ExactMarkedBoxSelection
public import Init.Data.List.Perm
public import Init.Data.List.Count

public section

namespace E138Regularity.PhysicalProbeSampling

/-- Select an actual box from an enumeration of the original sites.
A permutation certificate may reorder sites arbitrarily. Both the ambient
size and the count of original marks are transported without loss. -/
theorem core_actual_marked_box {X : Type} (mark : X → Bool) (first : List X)
    (rest : List (List X)) (original : List X) (cover : (first::rest).flatten.Perm original)
    (num den : Nat) (density : original.length*num ≤ original.countP mark*den) :
    ∃ box ∈ first::rest, box.length*num≤box.countP mark*den := by
  let measure (b : List X) := (b.countP mark,b.length)
  have total (boxes : List (List X)) :
      totalBoxMarks (boxes.map measure)=boxes.flatten.countP mark ∧
      totalBoxVolume (boxes.map measure)=boxes.flatten.length := by
    induction boxes with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs ih =>
      change b.countP mark+totalBoxMarks (bs.map measure)=(b++bs.flatten).countP mark ∧
        b.length+totalBoxVolume (bs.map measure)=(b++bs.flatten).length
      rw [ih.1,ih.2,List.countP_append,List.length_append]
      exact ⟨rfl,rfl⟩
  have whole : totalBoxVolume ((first::rest).map measure)*num ≤
      totalBoxMarks ((first::rest).map measure)*den := by
    rw [(total _).1,(total _).2,cover.length_eq,List.Perm.countP_eq mark cover]
    exact density
  obtain ⟨c,member,good⟩ := exact_marked_box_selection num den (measure first) (rest.map measure) whole
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp (show c ∈ (first::rest).map measure from member)
  refine ⟨b,hb,?_⟩
  subst c
  exact good

end E138Regularity.PhysicalProbeSampling
