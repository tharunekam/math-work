import FourDoubleValues
import ZeroSingleSigned
namespace PentominoZeroEdge
open PentominoShallowDiagonal
open PentominoPhysicalZones (cornerResidues doubleLists)
open PentominoOrdinaryFrontier (allowed transposeType)

def possibleMarks (p q : Nat) := (List.range 6).flatMap (fun r=>
  ((List.range 15).filter (fun y=>PentominoSpent.accepts p q r y)).map (fun y=>(r,y)))

theorem is_mark {p q r y : Nat} (rb : r<6) (yb : y<15) (ok : PentominoSpent.accepts p q r y=true) :
    (r,y)∈possibleMarks p q :=
  List.mem_flatMap.mpr ⟨r,List.mem_range.mpr rb,List.mem_map.mpr
    ⟨y,List.mem_filter.mpr ⟨List.mem_range.mpr yb,ok⟩,rfl⟩⟩

def doubleGroup (a b c d : Nat) :=
  !(allowed 0 a c && allowed 0 b d) ||
  let known := cornerResidues 0 (doubleLists a b c d)
  (possibleMarks (transposeType a) (transposeType b)).all (fun p=>
    (possibleMarks (transposeType c) (transposeType d)).all (fun q=>
    !(signature ((p.2%6,p.1)::loosePoint false q.1 q.2::known) == ((0:Int),0,0,0))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem double_zero_table : (List.range 4).all (fun a=>(List.range 4).all (fun b=>(List.range 4).all
  (fun c=>(List.range 4).all (fun d=>doubleGroup a b c d))))=true := by decide +kernel

theorem double_no_tags {a b c d r y s z : Nat} (av : a<4) (bv : b<4) (cv : c<4) (dv : d<4)
    (rv : r<6) (yv : y<15) (sv : s<6) (zv : z<15) (west : allowed 0 a c=true) (east : allowed 0 b d=true)
    (north : PentominoSpent.accepts (transposeType a) (transposeType b) r y=true)
    (south : PentominoSpent.accepts (transposeType c) (transposeType d) s z=true) :
    signature ((y%6,r)::loosePoint false s z::cornerResidues 0 (doubleLists a b c d))≠((0:Int),0,0,0) := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    double_zero_table a (List.mem_range.mpr av)) b (List.mem_range.mpr bv)) c (List.mem_range.mpr cv))
    d (List.mem_range.mpr dv)
  simp only [doubleGroup,west,east,Bool.and_self,Bool.not_true,Bool.false_or] at g
  have check := List.all_eq_true.mp (List.all_eq_true.mp g _ (is_mark rv yv north)) _ (is_mark sv zv south)
  simpa using check

end PentominoZeroEdge
#print axioms PentominoZeroEdge.double_no_tags
