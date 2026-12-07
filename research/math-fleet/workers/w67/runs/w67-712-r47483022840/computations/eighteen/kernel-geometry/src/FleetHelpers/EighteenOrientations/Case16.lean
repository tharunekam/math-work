prelude
import FleetHelpers.EighteenOrientations.Model08
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows16 : Word := #[85040, 188929, 157185, 216065, 462, 462, 222209, 176641, 176641, 67704, 37762, 4550, 126, 68664, 45952, 2172, 37254, 85040]
def blocks16 : Word := #[176641, 462, 85040]
def counts16 : Word := #[81, 70, 64, 55, 47, 44, 38, 21, 16, 16, 12, 11, 4, 4, 2, 1, 0, 0]
theorem cert16_dim : dimensions ordinary08 rows16 blocks16 counts16 = true := by decide +kernel
theorem cert16_vertex00 : vertexGeometry rows16 blocks16 0 = true := by decide +kernel
theorem cert16_ordinary00 : ordinaryGeometry ordinary08 rows16 counts16 0 = true := by decide +kernel
theorem cert16_vertex01 : vertexGeometry rows16 blocks16 1 = true := by decide +kernel
theorem cert16_ordinary01 : ordinaryGeometry ordinary08 rows16 counts16 1 = true := by decide +kernel
theorem cert16_vertex02 : vertexGeometry rows16 blocks16 2 = true := by decide +kernel
theorem cert16_ordinary02 : ordinaryGeometry ordinary08 rows16 counts16 2 = true := by decide +kernel
theorem cert16_vertex03 : vertexGeometry rows16 blocks16 3 = true := by decide +kernel
theorem cert16_ordinary03 : ordinaryGeometry ordinary08 rows16 counts16 3 = true := by decide +kernel
theorem cert16_vertex04 : vertexGeometry rows16 blocks16 4 = true := by decide +kernel
theorem cert16_ordinary04 : ordinaryGeometry ordinary08 rows16 counts16 4 = true := by decide +kernel
theorem cert16_vertex05 : vertexGeometry rows16 blocks16 5 = true := by decide +kernel
theorem cert16_ordinary05 : ordinaryGeometry ordinary08 rows16 counts16 5 = true := by decide +kernel
theorem cert16_vertex06 : vertexGeometry rows16 blocks16 6 = true := by decide +kernel
theorem cert16_ordinary06 : ordinaryGeometry ordinary08 rows16 counts16 6 = true := by decide +kernel
theorem cert16_vertex07 : vertexGeometry rows16 blocks16 7 = true := by decide +kernel
theorem cert16_ordinary07 : ordinaryGeometry ordinary08 rows16 counts16 7 = true := by decide +kernel
theorem cert16_vertex08 : vertexGeometry rows16 blocks16 8 = true := by decide +kernel
theorem cert16_ordinary08 : ordinaryGeometry ordinary08 rows16 counts16 8 = true := by decide +kernel
theorem cert16_vertex09 : vertexGeometry rows16 blocks16 9 = true := by decide +kernel
theorem cert16_ordinary09 : ordinaryGeometry ordinary08 rows16 counts16 9 = true := by decide +kernel
theorem cert16_vertex10 : vertexGeometry rows16 blocks16 10 = true := by decide +kernel
theorem cert16_ordinary10 : ordinaryGeometry ordinary08 rows16 counts16 10 = true := by decide +kernel
theorem cert16_vertex11 : vertexGeometry rows16 blocks16 11 = true := by decide +kernel
theorem cert16_ordinary11 : ordinaryGeometry ordinary08 rows16 counts16 11 = true := by decide +kernel
theorem cert16_vertex12 : vertexGeometry rows16 blocks16 12 = true := by decide +kernel
theorem cert16_ordinary12 : ordinaryGeometry ordinary08 rows16 counts16 12 = true := by decide +kernel
theorem cert16_vertex13 : vertexGeometry rows16 blocks16 13 = true := by decide +kernel
theorem cert16_ordinary13 : ordinaryGeometry ordinary08 rows16 counts16 13 = true := by decide +kernel
theorem cert16_vertex14 : vertexGeometry rows16 blocks16 14 = true := by decide +kernel
theorem cert16_ordinary14 : ordinaryGeometry ordinary08 rows16 counts16 14 = true := by decide +kernel
theorem cert16_vertex15 : vertexGeometry rows16 blocks16 15 = true := by decide +kernel
theorem cert16_ordinary15 : ordinaryGeometry ordinary08 rows16 counts16 15 = true := by decide +kernel
theorem cert16_vertex16 : vertexGeometry rows16 blocks16 16 = true := by decide +kernel
theorem cert16_ordinary16 : ordinaryGeometry ordinary08 rows16 counts16 16 = true := by decide +kernel
theorem cert16_vertex17 : vertexGeometry rows16 blocks16 17 = true := by decide +kernel
theorem cert16_ordinary17 : ordinaryGeometry ordinary08 rows16 counts16 17 = true := by decide +kernel

def verified16 : Prop :=
    dimensions ordinary08 rows16 blocks16 counts16 = true ∧
    vertexGeometry rows16 blocks16 0 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 0 = true ∧
    vertexGeometry rows16 blocks16 1 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 1 = true ∧
    vertexGeometry rows16 blocks16 2 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 2 = true ∧
    vertexGeometry rows16 blocks16 3 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 3 = true ∧
    vertexGeometry rows16 blocks16 4 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 4 = true ∧
    vertexGeometry rows16 blocks16 5 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 5 = true ∧
    vertexGeometry rows16 blocks16 6 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 6 = true ∧
    vertexGeometry rows16 blocks16 7 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 7 = true ∧
    vertexGeometry rows16 blocks16 8 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 8 = true ∧
    vertexGeometry rows16 blocks16 9 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 9 = true ∧
    vertexGeometry rows16 blocks16 10 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 10 = true ∧
    vertexGeometry rows16 blocks16 11 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 11 = true ∧
    vertexGeometry rows16 blocks16 12 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 12 = true ∧
    vertexGeometry rows16 blocks16 13 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 13 = true ∧
    vertexGeometry rows16 blocks16 14 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 14 = true ∧
    vertexGeometry rows16 blocks16 15 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 15 = true ∧
    vertexGeometry rows16 blocks16 16 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 16 = true ∧
    vertexGeometry rows16 blocks16 17 = true ∧
    ordinaryGeometry ordinary08 rows16 counts16 17 = true
theorem valid16 : verified16 :=
  ⟨cert16_dim, cert16_vertex00, cert16_ordinary00, cert16_vertex01, cert16_ordinary01, cert16_vertex02, cert16_ordinary02, cert16_vertex03, cert16_ordinary03, cert16_vertex04, cert16_ordinary04, cert16_vertex05, cert16_ordinary05, cert16_vertex06, cert16_ordinary06, cert16_vertex07, cert16_ordinary07, cert16_vertex08, cert16_ordinary08, cert16_vertex09, cert16_ordinary09, cert16_vertex10, cert16_ordinary10, cert16_vertex11, cert16_ordinary11, cert16_vertex12, cert16_ordinary12, cert16_vertex13, cert16_ordinary13, cert16_vertex14, cert16_ordinary14, cert16_vertex15, cert16_ordinary15, cert16_vertex16, cert16_ordinary16, cert16_vertex17, cert16_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid16
