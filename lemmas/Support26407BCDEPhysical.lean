prelude
import Support26407BranchDecode
import Support26407BCDEPattern

namespace Support26407BCDEPhysical
open Support26407DirectMasks Support26407PackingPhysical

/-- Apply the BCDE classification directly to the original named Y intersection. -/
theorem of_named_intersection {V : List Nat}
    (classified : (names .y).filter (fun p => V.contains p) ∈
      Support26407BranchConclusion.intersections .y)
    (absent : 10747903 ∉ V) :
    (names .y).filter (fun p => V.contains p) = [13520383,13676287,13770751,16777183] ∧
    13520383 ∈ V ∧ 13676287 ∈ V ∧ 13770751 ∈ V ∧ 16777183 ∈ V ∧ 33554167 ∉ V := by
  rw [Support26407BranchConclusion.y_intersections] at classified
  exact Support26407BCDEPattern.classify classified absent

/-- The original classified physical mask suffices, without a separate named-row hypothesis. -/
theorem of_actual_mask {V : List Nat}
    (classified : actual .y V ∈ Support26407PackingRows.candidates .y)
    (absent : 10747903 ∉ V) :
    (names .y).filter (fun p => V.contains p) = [13520383,13676287,13770751,16777183] ∧
    13520383 ∈ V ∧ 13676287 ∈ V ∧ 13770751 ∈ V ∧ 16777183 ∈ V ∧ 33554167 ∉ V :=
  of_named_intersection (Support26407BranchConclusion.decode .y V classified) absent

#print axioms of_named_intersection
#print axioms of_actual_mask
end Support26407BCDEPhysical
