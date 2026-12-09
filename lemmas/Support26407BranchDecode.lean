prelude
import Support26407PackingMembership
import Support26407PackingRows

namespace Support26407BranchConclusion
open Support26407DirectMasks Support26407PackingPhysical

/-- The allowed intersections in the same order as the declared bit names. -/
def intersections (arm : Arm) : List (List Nat) :=
  (Support26407PackingRows.candidates arm).map (Support26407DirectMasks.selected arm)

theorem decode (arm : Arm) (V : List Nat) (h : actual arm V ∈ Support26407PackingRows.candidates arm) :
    (names arm).filter (fun q => V.contains q) ∈ intersections arm := by
  have mem := List.mem_map_of_mem (f:=Support26407DirectMasks.selected arm) h
  change Support26407DirectMasks.choose (actual arm V) (names arm) ∈ intersections arm at mem
  rw [actual,Support26407PhysicalMask.choose_encode] at mem
  exact mem

theorem x_intersections : intersections .x =
    [[671743],[1048447,2096893],[671743,4194271],[1048447,2096893,4194271]] := by decide +kernel

theorem y_intersections : intersections .y =
    [[10747903,13676287,13770751,16777183],[13520383,13676287,13770751,16777183],
     [10747903,13520383,13676287,33554167],[10747903,13520383,13770751,33554167],
     [10747903,13676287,13770751,33554167]] := by decide +kernel

#print axioms decode
#print axioms x_intersections
#print axioms y_intersections
end Support26407BranchConclusion
