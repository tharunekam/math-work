import SingleTripleValues
namespace PentominoPhysicalZones
open PentominoShallowDiagonal
open PentominoOrdinaryFrontier (allowed)

def doubleLists (a b c d : Nat) (s t : Bool) : List Cell :=
  if s then (if t then pair d else pair c) else (if t then pair b else pair a)

def pointClass (i : Nat) : Cell := (i/6,i%6)

def doubleCheck (a b c d : Nat) :=
  !(allowed 4 a c && allowed 4 b d) || (a==0 && b==0) || (c==0 && d==0) ||
  let known := cornerResidues 4 (doubleLists a b c d)
  (List.range 36).all (fun i=>(List.range 36).all (fun j=>
    !(signature (pointClass i::pointClass j::known) == ((0:Int),0,0,0))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem double_table : (List.range 4).all (fun a=>(List.range 4).all (fun b=>(List.range 4).all
    (fun c=>(List.range 4).all (fun d=>doubleCheck a b c d))))=true := by decide +kernel

theorem equal_from_signed {a b c d : Nat} (av : a<4) (bv : b<4) (cv : c<4) (dv : d<4)
    (x y : Cell) (xx : x.1<6 ∧ x.2<6) (yy : y.1<6 ∧ y.2<6)
    (west : allowed 4 a c=true) (east : allowed 4 b d=true)
    (sign : signature (x::y::cornerResidues 4 (doubleLists a b c d))=((0:Int),0,0,0)) :
    (a=0 ∧ b=0) ∨ (c=0 ∧ d=0) := by
  by_contra no
  obtain ⟨f,g⟩ := not_or.mp no
  have tableResult := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    double_table a (List.mem_range.mpr av)) b (List.mem_range.mpr bv)) c (List.mem_range.mpr cv))
    d (List.mem_range.mpr dv)
  have na : (a==0 && b==0)=false := by simpa using f
  have nc : (c==0 && d==0)=false := by simpa using g
  simp only [doubleCheck,west,east,Bool.and_self,Bool.not_true,na,nc,Bool.false_or] at tableResult
  have index (p : Cell) (bounds : p.1<6 ∧ p.2<6) : 6*p.1+p.2<36 ∧ pointClass (6*p.1+p.2)=p := by
    obtain ⟨u,v⟩ := p
    change u<6 ∧ v<6 at bounds
    refine ⟨by omega,Prod.ext ?_ ?_⟩ <;> dsimp [pointClass] <;> omega
  obtain ⟨ib,ie⟩ := index x xx
  obtain ⟨jb,je⟩ := index y yy
  have check := List.all_eq_true.mp (List.all_eq_true.mp tableResult _ (List.mem_range.mpr ib)) _ (List.mem_range.mpr jb)
  simp [ie,je,sign] at check

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.equal_from_signed
