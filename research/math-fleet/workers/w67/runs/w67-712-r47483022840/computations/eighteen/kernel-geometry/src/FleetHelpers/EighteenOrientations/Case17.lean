prelude
import FleetHelpers.EighteenOrientations.Model08
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows17 : Word := #[85040, 188929, 157185, 216065, 462, 216080, 222209, 366, 176641, 67704, 37762, 4550, 126, 68664, 45952, 2172, 37254, 45697]
def blocks17 : Word := #[45697, 366, 216080]
def counts17 : Word := #[81, 70, 64, 55, 47, 44, 38, 21, 16, 16, 12, 11, 4, 4, 2, 1, 0, 0]
theorem cert17_dim : dimensions ordinary08 rows17 blocks17 counts17 = true := by decide +kernel
theorem cert17_vertex00 : vertexGeometry rows17 blocks17 0 = true := by decide +kernel
theorem cert17_ordinary00 : ordinaryGeometry ordinary08 rows17 counts17 0 = true := by decide +kernel
theorem cert17_vertex01 : vertexGeometry rows17 blocks17 1 = true := by decide +kernel
theorem cert17_ordinary01 : ordinaryGeometry ordinary08 rows17 counts17 1 = true := by decide +kernel
theorem cert17_vertex02 : vertexGeometry rows17 blocks17 2 = true := by decide +kernel
theorem cert17_ordinary02 : ordinaryGeometry ordinary08 rows17 counts17 2 = true := by decide +kernel
theorem cert17_vertex03 : vertexGeometry rows17 blocks17 3 = true := by decide +kernel
theorem cert17_ordinary03 : ordinaryGeometry ordinary08 rows17 counts17 3 = true := by decide +kernel
theorem cert17_vertex04 : vertexGeometry rows17 blocks17 4 = true := by decide +kernel
theorem cert17_ordinary04 : ordinaryGeometry ordinary08 rows17 counts17 4 = true := by decide +kernel
theorem cert17_vertex05 : vertexGeometry rows17 blocks17 5 = true := by decide +kernel
theorem cert17_ordinary05 : ordinaryGeometry ordinary08 rows17 counts17 5 = true := by decide +kernel
theorem cert17_vertex06 : vertexGeometry rows17 blocks17 6 = true := by decide +kernel
theorem cert17_ordinary06 : ordinaryGeometry ordinary08 rows17 counts17 6 = true := by decide +kernel
theorem cert17_vertex07 : vertexGeometry rows17 blocks17 7 = true := by decide +kernel
theorem cert17_ordinary07 : ordinaryGeometry ordinary08 rows17 counts17 7 = true := by decide +kernel
theorem cert17_vertex08 : vertexGeometry rows17 blocks17 8 = true := by decide +kernel
theorem cert17_ordinary08 : ordinaryGeometry ordinary08 rows17 counts17 8 = true := by decide +kernel
theorem cert17_vertex09 : vertexGeometry rows17 blocks17 9 = true := by decide +kernel
theorem cert17_ordinary09 : ordinaryGeometry ordinary08 rows17 counts17 9 = true := by decide +kernel
theorem cert17_vertex10 : vertexGeometry rows17 blocks17 10 = true := by decide +kernel
theorem cert17_ordinary10 : ordinaryGeometry ordinary08 rows17 counts17 10 = true := by decide +kernel
theorem cert17_vertex11 : vertexGeometry rows17 blocks17 11 = true := by decide +kernel
theorem cert17_ordinary11 : ordinaryGeometry ordinary08 rows17 counts17 11 = true := by decide +kernel
theorem cert17_vertex12 : vertexGeometry rows17 blocks17 12 = true := by decide +kernel
theorem cert17_ordinary12 : ordinaryGeometry ordinary08 rows17 counts17 12 = true := by decide +kernel
theorem cert17_vertex13 : vertexGeometry rows17 blocks17 13 = true := by decide +kernel
theorem cert17_ordinary13 : ordinaryGeometry ordinary08 rows17 counts17 13 = true := by decide +kernel
theorem cert17_vertex14 : vertexGeometry rows17 blocks17 14 = true := by decide +kernel
theorem cert17_ordinary14 : ordinaryGeometry ordinary08 rows17 counts17 14 = true := by decide +kernel
theorem cert17_vertex15 : vertexGeometry rows17 blocks17 15 = true := by decide +kernel
theorem cert17_ordinary15 : ordinaryGeometry ordinary08 rows17 counts17 15 = true := by decide +kernel
theorem cert17_vertex16 : vertexGeometry rows17 blocks17 16 = true := by decide +kernel
theorem cert17_ordinary16 : ordinaryGeometry ordinary08 rows17 counts17 16 = true := by decide +kernel
theorem cert17_vertex17 : vertexGeometry rows17 blocks17 17 = true := by decide +kernel
theorem cert17_ordinary17 : ordinaryGeometry ordinary08 rows17 counts17 17 = true := by decide +kernel

def verified17 : Prop :=
    dimensions ordinary08 rows17 blocks17 counts17 = true ∧
    vertexGeometry rows17 blocks17 0 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 0 = true ∧
    vertexGeometry rows17 blocks17 1 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 1 = true ∧
    vertexGeometry rows17 blocks17 2 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 2 = true ∧
    vertexGeometry rows17 blocks17 3 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 3 = true ∧
    vertexGeometry rows17 blocks17 4 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 4 = true ∧
    vertexGeometry rows17 blocks17 5 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 5 = true ∧
    vertexGeometry rows17 blocks17 6 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 6 = true ∧
    vertexGeometry rows17 blocks17 7 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 7 = true ∧
    vertexGeometry rows17 blocks17 8 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 8 = true ∧
    vertexGeometry rows17 blocks17 9 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 9 = true ∧
    vertexGeometry rows17 blocks17 10 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 10 = true ∧
    vertexGeometry rows17 blocks17 11 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 11 = true ∧
    vertexGeometry rows17 blocks17 12 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 12 = true ∧
    vertexGeometry rows17 blocks17 13 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 13 = true ∧
    vertexGeometry rows17 blocks17 14 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 14 = true ∧
    vertexGeometry rows17 blocks17 15 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 15 = true ∧
    vertexGeometry rows17 blocks17 16 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 16 = true ∧
    vertexGeometry rows17 blocks17 17 = true ∧
    ordinaryGeometry ordinary08 rows17 counts17 17 = true
theorem valid17 : verified17 :=
  ⟨cert17_dim, cert17_vertex00, cert17_ordinary00, cert17_vertex01, cert17_ordinary01, cert17_vertex02, cert17_ordinary02, cert17_vertex03, cert17_ordinary03, cert17_vertex04, cert17_ordinary04, cert17_vertex05, cert17_ordinary05, cert17_vertex06, cert17_ordinary06, cert17_vertex07, cert17_ordinary07, cert17_vertex08, cert17_ordinary08, cert17_vertex09, cert17_ordinary09, cert17_vertex10, cert17_ordinary10, cert17_vertex11, cert17_ordinary11, cert17_vertex12, cert17_ordinary12, cert17_vertex13, cert17_ordinary13, cert17_vertex14, cert17_ordinary14, cert17_vertex15, cert17_ordinary15, cert17_vertex16, cert17_ordinary16, cert17_vertex17, cert17_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid17
