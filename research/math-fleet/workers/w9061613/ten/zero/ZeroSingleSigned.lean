import ZeroSinglesGroups
import ZeroSquare
import SingleTripleValues
import SpentMasks
namespace PentominoZeroEdge
open PentominoShallowDiagonal
open PentominoPhysicalZones (cornerResidues oneLists)
open PentominoOrdinaryFrontier (transposeType allowed)

def loosePoint (east : Bool) (r y : Nat) : Cell :=
  if east then actual 0 false true (r,y) else actual 0 true false (y,r)
def marker (east : Bool) (b c d r y : Nat) :=
  if east then PentominoSpent.accepts b d r y else PentominoSpent.accepts (transposeType c) (transposeType d) r y
def otherEdge (east : Bool) (b c d : Nat) :=
  if east then allowed 0 (transposeType c) (transposeType d) else allowed 0 b d
def rejected (i b c : Nat) :=
  (i==451 || i==539) || (secondaryBlocks i (576+c) || secondaryBlocks (transposed i) (transposed (576+b)))

def groupTag (east : Bool) (b c d : Nat) :=
  !(otherEdge east b c d) ||
  let candidates := (List.range 576).filter (fun i=>nw 0 i b c)
  candidates.all (fun i=>
    let known := cornerResidues 0 (oneLists i b c d)
    (List.range 6).all (fun r=>(List.range 15).all (fun y=>
      !(marker east b c d r y) || !(signature (loosePoint east r y::known) == ((0:Int),0,0,0)) || rejected i b c)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem tagged_table : ∀ s : Bool,(List.range 4).all (fun b=>(List.range 4).all (fun c=>
    (List.range 4).all (fun d=>groupTag s b c d)))=true := by decide +kernel

theorem located_rejection {i b c d r y : Nat} (east : Bool) (iv : i<576) (bv : b<4) (cv : c<4) (dv : d<4)
    (rb : r<6) (yb : y<15) (incident : nw 0 i b c=true) (ordinary : otherEdge east b c d=true)
    (one : marker east b c d r y=true)
    (signed : signature (loosePoint east r y::cornerResidues 0 (oneLists i b c d))=((0:Int),0,0,0)) :
    (i=451 ∨ i=539) ∨ (secondaryBlocks i (576+c)=true ∨ secondaryBlocks (transposed i) (transposed (576+b))=true) := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (tagged_table east) b
    (List.mem_range.mpr bv)) c (List.mem_range.mpr cv)) d (List.mem_range.mpr dv)
  simp only [groupTag,ordinary,Bool.not_true,Bool.false_or] at g
  have member : i∈(List.range 576).filter (fun j=>nw 0 j b c) := List.mem_filter.mpr ⟨List.mem_range.mpr iv,incident⟩
  have point := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp g i member) r
    (List.mem_range.mpr rb)) y (List.mem_range.mpr yb)
  simpa [one,signed,rejected] using point

end PentominoZeroEdge
#print axioms PentominoZeroEdge.located_rejection
