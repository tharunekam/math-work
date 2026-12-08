import AdjacentValues
namespace PentominoPhysicalZones
open PentominoShallowDiagonal
open PentominoOrdinaryFrontier (allowed transposeType)

def oneLists (i b c d : Nat) (s t : Bool) : List Cell :=
  if s then (if t then pair d else pair c) else (if t then pair b else triple i)

def oneOutside (i b c : Nat) :=
  !(((i==220 || i==572) && c==3) || ((i==108 || i==448) && b==2))

def oneCompatible (i b c d : Nat) :=
  nw 4 i b c && (allowed 4 b d || allowed 4 (transposeType c) (transposeType d)) && oneOutside i b c

def singleGroup (b c d : Nat) :=
  let choices := (List.range 576).filter (fun i=>oneCompatible i b c d)
  choices.all fun i=>
    let known := cornerResidues 4 (oneLists i b c d)
    (List.range 6).all fun x=>(List.range 6).all fun y=>
      !(signature ((x,y)::known) == ((0:Int),0,0,0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem single_groups : (List.range 4).all (fun b=>(List.range 4).all (fun c=>(List.range 4).all
    (fun d=>singleGroup b c d)))=true := by decide +kernel

theorem no_single_values {i b c d x y : Nat} (iv : i<576) (bv : b<4) (cv : c<4) (dv : d<4)
    (xb : x<6) (yb : y<6) (flags : nw 4 i b c=true)
    (ordinary : allowed 4 b d=true ∨ allowed 4 (transposeType c) (transposeType d)=true)
    (clean : ¬((i=220 ∨ i=572) ∧ c=3) ∧ ¬((i=108 ∨ i=448) ∧ b=2)) :
    signature ((x,y)::cornerResidues 4 (oneLists i b c d))≠((0:Int),0,0,0) := by
  have allc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp single_groups b
    (List.mem_range.mpr bv)) c (List.mem_range.mpr cv)) d (List.mem_range.mpr dv)
  have outside : oneOutside i b c=true := by simpa [oneOutside,not_or] using clean
  have ok : oneCompatible i b c d=true := by
    simp only [oneCompatible,flags,Bool.true_and,outside,Bool.and_true,Bool.or_eq_true]
    exact ordinary
  have member : i∈(List.range 576).filter (fun j=>oneCompatible j b c d) := List.mem_filter.mpr ⟨List.mem_range.mpr iv,ok⟩
  have entry := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allc i member) x
    (List.mem_range.mpr xb)) y (List.mem_range.mpr yb)
  simpa using entry

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.no_single_values
