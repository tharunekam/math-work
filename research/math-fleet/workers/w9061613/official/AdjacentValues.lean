import PhysicalDiagonalCharge
import EvenDiagonalFilter
namespace PentominoPhysicalZones
open PentominoShallowDiagonal
open PentominoOrdinaryFrontier (allowed transposeType)

def adjacentLists (a u b c : Nat) (s t : Bool) : List Cell :=
  if s then (if t then pair c else pair b) else (if t then triple u else triple a)

def adjacentPossible (i p : Nat) :=
  (flag (projection i false) 4).testBit p && !(i==434 && p==3)

def adjacentGroup (b c : Nat) :=
  !(allowed 4 (transposeType b) (transposeType c)) ||
  let left := (List.range 576).filter (fun i=>adjacentPossible i b)
  let right := (List.range 576).filter (fun i=>adjacentPossible i c)
  left.all (fun a=>right.all (fun u=>
    !(signature (cornerResidues 4 (adjacentLists a u b c)) == ((0:Int),0,0,0))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adjacent_groups : (List.range 4).all (fun b=>(List.range 4).all (fun c=>adjacentGroup b c))=true := by
  decide +kernel

theorem no_adjacent_values {a u b c : Nat} (av : a<576) (uv : u<576) (bv : b<4) (cv : c<4)
    (left : (flag (projection a false) 4).testBit b=true ∧ ¬(a=434 ∧ b=3))
    (right : (flag (projection u false) 4).testBit c=true ∧ ¬(u=434 ∧ c=3))
    (bottom : allowed 4 (transposeType b) (transposeType c)=true) :
    signature (cornerResidues 4 (adjacentLists a u b c))≠((0:Int),0,0,0) := by
  have group := List.all_eq_true.mp (List.all_eq_true.mp adjacent_groups b (List.mem_range.mpr bv))
    c (List.mem_range.mpr cv)
  simp only [adjacentGroup,bottom,Bool.not_true,Bool.false_or] at group
  have l : a∈(List.range 576).filter (fun i=>adjacentPossible i b) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr av,by simpa [adjacentPossible,left.1] using left.2⟩
  have r : u∈(List.range 576).filter (fun i=>adjacentPossible i c) := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr uv,by simpa [adjacentPossible,right.1] using right.2⟩
  have result := List.all_eq_true.mp (List.all_eq_true.mp group a l) u r
  simpa using result

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.no_adjacent_values
