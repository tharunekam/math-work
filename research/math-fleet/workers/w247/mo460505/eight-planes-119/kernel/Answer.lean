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
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.Answer
def rows9 : List (List Nat) := []
theorem step9 : Good rows9 G8.m71 G8.m71 0 := Good.empty G8.m71
def rows8 := G8.rows ++ rows9
theorem step8 : Good rows8 G8.m64 G8.m71 222 :=
  @Good.append G8.rows rows9 G8.m64 G8.m71 G8.m71 222 0 G8.checked step9
def rows7 := G7.rows ++ rows8
theorem step7 : Good rows7 G7.m56 G8.m71 510 :=
  @Good.append G7.rows rows8 G7.m56 G7.m64 G8.m71 288 222 G7.checked step8
def rows6 := G6.rows ++ rows7
theorem step6 : Good rows6 G6.m48 G8.m71 798 :=
  @Good.append G6.rows rows7 G6.m48 G6.m56 G8.m71 288 510 G6.checked step7
def rows5 := G5.rows ++ rows6
theorem step5 : Good rows5 G5.m40 G8.m71 1086 :=
  @Good.append G5.rows rows6 G5.m40 G5.m48 G8.m71 288 798 G5.checked step6
def rows4 := G4.rows ++ rows5
theorem step4 : Good rows4 G4.m32 G8.m71 1374 :=
  @Good.append G4.rows rows5 G4.m32 G4.m40 G8.m71 288 1086 G4.checked step5
def rows3 := G3.rows ++ rows4
theorem step3 : Good rows3 G3.m24 G8.m71 1662 :=
  @Good.append G3.rows rows4 G3.m24 G3.m32 G8.m71 288 1374 G3.checked step4
def rows2 := G2.rows ++ rows3
theorem step2 : Good rows2 G2.m16 G8.m71 1950 :=
  @Good.append G2.rows rows3 G2.m16 G2.m24 G8.m71 288 1662 G2.checked step3
def rows1 := G1.rows ++ rows2
theorem step1 : Good rows1 G1.m8 G8.m71 2238 :=
  @Good.append G1.rows rows2 G1.m8 G1.m16 G8.m71 288 1950 G1.checked step2
def rows0 := G0.rows ++ rows1
theorem step0 : Good rows0 G0.m0 G8.m71 2446 :=
  @Good.append G0.rows rows1 G0.m0 G0.m8 G8.m71 208 2238 G0.checked step1
abbrev ambient := rows0
theorem noAmbientPairTwice : (ambient.flatMap codes).Nodup := (insertCodes_sound _ _ step0.safe).1
theorem allAmbientLinesWellFormed : ambient.all validLine = true := step0.valid
theorem ambientSize : ambient.length = 2446 ∧ (ambient.flatMap codes).length = 7338 := ⟨step0.rowCount,step0.pairCount⟩
def external : List Plane := [G0.p0, G0.p1, G0.p2, G0.p3, G0.p4, G0.p5, G0.p6, G0.p7]
theorem externalRows : external.flatMap Plane.triples = G0.rows := rfl
theorem signedLinesInAmbient (p : Plane) (hp : p ∈ external) (r : List Nat) (hr : r ∈ p.triples) : r ∈ ambient := by
  apply List.mem_append_left
  rw [←externalRows]
  exact List.mem_flatMap.mpr ⟨p,hp,hr⟩
theorem externalSize : external.length = 8 := rfl
theorem closedExternal : external.all closedPlane = true := by
  simp [external,G0.plane0,G0.plane1,G0.plane2,G0.plane3,G0.plane4,G0.plane5,G0.plane6,G0.plane7]
theorem disjointExternal : disjoint external = true := by decide +kernel
#print axioms noAmbientPairTwice
#print axioms allAmbientLinesWellFormed
#print axioms ambientSize
#print axioms signedLinesInAmbient
#print axioms externalSize
#print axioms closedExternal
#print axioms disjointExternal
end MO460505.Ambient.Answer
