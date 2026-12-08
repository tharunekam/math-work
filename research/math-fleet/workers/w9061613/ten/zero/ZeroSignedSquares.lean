import ZeroSquare
import AdjacentValues
namespace PentominoZeroEdge
open PentominoPhysicalZones (adjacentLists cornerResidues)
open PentominoShallowDiagonal
open PentominoOrdinaryFrontier (allowed transposeType)

def diagonalGroup (b c : Nat) :=
  let first := (List.range 576).filter (fun a=>nw 0 a b c)
  let second := (List.range 576).filter (fun u=>se 0 u b c)
  first.all (fun a=>second.all (fun u=>
    !(signature (four 0 a b c u) == ((0:Int),0,0,0)) || blockedSquare a (576+b) (576+c) u))

def adjacentGroup (b c : Nat) :=
  !(allowed 0 (transposeType b) (transposeType c)) ||
  let first := (List.range 576).filter (fun a=>(flag (projection a false) 0).testBit b)
  let second := (List.range 576).filter (fun u=>(flag (projection u false) 0).testBit c)
  first.all (fun a=>second.all (fun u=>
    !(signature (cornerResidues 0 (adjacentLists a u b c)) == ((0:Int),0,0,0)) ||
    blockedSquare a u (576+b) (576+c)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem diagrams : (List.range 4).all (fun b=>(List.range 4).all (fun c=>diagonalGroup b c))=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem adjacent_diagrams : (List.range 4).all (fun b=>(List.range 4).all (fun c=>adjacentGroup b c))=true := by
  decide +kernel

theorem diagonal_blocked {a u b c : Nat} (av : a<576) (uv : u<576) (bv : b<4) (cv : c<4)
    (nw' : nw 0 a b c=true) (se' : se 0 u b c=true)
    (signed : signature (four 0 a b c u)=((0:Int),0,0,0)) : blockedSquare a (576+b) (576+c) u=true := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp diagrams b (List.mem_range.mpr bv)) c (List.mem_range.mpr cv)
  have lm : a∈(List.range 576).filter (fun j=>nw 0 j b c) := List.mem_filter.mpr ⟨List.mem_range.mpr av,nw'⟩
  have rm : u∈(List.range 576).filter (fun j=>se 0 j b c) := List.mem_filter.mpr ⟨List.mem_range.mpr uv,se'⟩
  have pair := List.all_eq_true.mp (List.all_eq_true.mp g a lm) u rm
  simpa [signed] using pair

theorem adjacent_blocked {a u b c : Nat} (av : a<576) (uv : u<576) (bv : b<4) (cv : c<4)
    (l : (flag (projection a false) 0).testBit b=true) (r : (flag (projection u false) 0).testBit c=true)
    (bottom : allowed 0 (transposeType b) (transposeType c)=true)
    (signed : signature (cornerResidues 0 (adjacentLists a u b c))=((0:Int),0,0,0)) :
    blockedSquare a u (576+b) (576+c)=true := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp adjacent_diagrams b (List.mem_range.mpr bv)) c (List.mem_range.mpr cv)
  simp only [adjacentGroup,bottom,Bool.not_true,Bool.false_or] at g
  have lm : a∈(List.range 576).filter (fun j=>(flag (projection j false) 0).testBit b) := List.mem_filter.mpr ⟨List.mem_range.mpr av,l⟩
  have rm : u∈(List.range 576).filter (fun j=>(flag (projection j false) 0).testBit c) := List.mem_filter.mpr ⟨List.mem_range.mpr uv,r⟩
  have pair := List.all_eq_true.mp (List.all_eq_true.mp g a lm) u rm
  simpa [signed] using pair

end PentominoZeroEdge
#print axioms PentominoZeroEdge.diagonal_blocked
#print axioms PentominoZeroEdge.adjacent_blocked
