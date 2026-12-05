prelude
import G0
import G1
import G2
import G3
import G4
import G5
import G6
import G7
import G8
import G9
import G10
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.Answer
def rows11 : List (List Nat) := []
theorem step11 : Good rows11 G10.m75 G10.m75 0 := Good.empty G10.m75
def rows10 := G10.rows ++ rows11
theorem step10 : Good rows10 G10.m74 G10.m75 22 :=
  @Good.append G10.rows rows11 G10.m74 G10.m75 G10.m75 22 0 G10.checked step11
def rows9 := G9.rows ++ rows10
theorem step9 : Good rows9 G9.m66 G10.m75 310 :=
  @Good.append G9.rows rows10 G9.m66 G9.m74 G10.m75 288 22 G9.checked step10
def rows8 := G8.rows ++ rows9
theorem step8 : Good rows8 G8.m58 G10.m75 598 :=
  @Good.append G8.rows rows9 G8.m58 G8.m66 G10.m75 288 310 G8.checked step9
def rows7 := G7.rows ++ rows8
theorem step7 : Good rows7 G7.m50 G10.m75 886 :=
  @Good.append G7.rows rows8 G7.m50 G7.m58 G10.m75 288 598 G7.checked step8
def rows6 := G6.rows ++ rows7
theorem step6 : Good rows6 G6.m42 G10.m75 1174 :=
  @Good.append G6.rows rows7 G6.m42 G6.m50 G10.m75 288 886 G6.checked step7
def rows5 := G5.rows ++ rows6
theorem step5 : Good rows5 G5.m34 G10.m75 1462 :=
  @Good.append G5.rows rows6 G5.m34 G5.m42 G10.m75 288 1174 G5.checked step6
def rows4 := G4.rows ++ rows5
theorem step4 : Good rows4 G4.m26 G10.m75 1750 :=
  @Good.append G4.rows rows5 G4.m26 G4.m34 G10.m75 288 1462 G4.checked step5
def rows3 := G3.rows ++ rows4
theorem step3 : Good rows3 G3.m18 G10.m75 2038 :=
  @Good.append G3.rows rows4 G3.m18 G3.m26 G10.m75 288 1750 G3.checked step4
def rows2 := G2.rows ++ rows3
theorem step2 : Good rows2 G2.m10 G10.m75 2326 :=
  @Good.append G2.rows rows3 G2.m10 G2.m18 G10.m75 288 2038 G2.checked step3
def rows1 := G1.rows ++ rows2
theorem step1 : Good rows1 G1.m2 G10.m75 2614 :=
  @Good.append G1.rows rows2 G1.m2 G1.m10 G10.m75 288 2326 G1.checked step2
def rows0 := G0.rows ++ rows1
theorem step0 : Good rows0 G0.m0 G10.m75 2666 :=
  @Good.append G0.rows rows1 G0.m0 G0.m2 G10.m75 52 2614 G0.checked step1
abbrev ambient := rows0
theorem noAmbientPairTwice : (ambient.flatMap codes).Nodup := (insertCodes_sound _ _ step0.safe).1
theorem allAmbientLinesWellFormed : ambient.all validLine = true := step0.valid
theorem ambientSize : ambient.length = 2666 ∧ (ambient.flatMap codes).length = 7998 := ⟨step0.rowCount,step0.pairCount⟩
def external : List Plane := [G0.p0, G0.p1]
theorem externalRows : external.flatMap Plane.triples = G0.rows := rfl
theorem signedLinesInAmbient (p : Plane) (hp : p ∈ external) (r : List Nat) (hr : r ∈ p.triples) : r ∈ ambient := by
  apply List.mem_append_left
  rw [←externalRows]
  exact List.mem_flatMap.mpr ⟨p,hp,hr⟩
theorem externalSize : external.length = 2 := rfl
theorem closedExternal : external.all closedPlane = true := by
  simp [external,G0.plane0,G0.plane1]
theorem disjointExternal : disjoint external = true := by decide +kernel
#print axioms noAmbientPairTwice
#print axioms allAmbientLinesWellFormed
#print axioms ambientSize
#print axioms signedLinesInAmbient
#print axioms externalSize
#print axioms closedExternal
#print axioms disjointExternal
end MO460505.Ambient.Answer
