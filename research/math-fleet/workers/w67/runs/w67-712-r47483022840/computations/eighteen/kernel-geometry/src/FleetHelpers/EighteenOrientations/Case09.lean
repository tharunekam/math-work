prelude
import FleetHelpers.EighteenOrientations.Model04
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows09 : Word := #[145152, 137088, 114755, 12036, 12036, 12036, 143104, 125, 249984, 249984, 249984, 114819, 2172, 118914, 123, 123, 123, 10300]
def blocks09 : Word := #[123, 12036, 249984]
def counts09 : Word := #[81, 74, 60, 58, 53, 48, 39, 13, 20, 15, 10, 11, 1, 3, 0, 0, 0, 0]
theorem cert09_dim : dimensions ordinary04 rows09 blocks09 counts09 = true := by decide +kernel
theorem cert09_vertex00 : vertexGeometry rows09 blocks09 0 = true := by decide +kernel
theorem cert09_ordinary00 : ordinaryGeometry ordinary04 rows09 counts09 0 = true := by decide +kernel
theorem cert09_vertex01 : vertexGeometry rows09 blocks09 1 = true := by decide +kernel
theorem cert09_ordinary01 : ordinaryGeometry ordinary04 rows09 counts09 1 = true := by decide +kernel
theorem cert09_vertex02 : vertexGeometry rows09 blocks09 2 = true := by decide +kernel
theorem cert09_ordinary02 : ordinaryGeometry ordinary04 rows09 counts09 2 = true := by decide +kernel
theorem cert09_vertex03 : vertexGeometry rows09 blocks09 3 = true := by decide +kernel
theorem cert09_ordinary03 : ordinaryGeometry ordinary04 rows09 counts09 3 = true := by decide +kernel
theorem cert09_vertex04 : vertexGeometry rows09 blocks09 4 = true := by decide +kernel
theorem cert09_ordinary04 : ordinaryGeometry ordinary04 rows09 counts09 4 = true := by decide +kernel
theorem cert09_vertex05 : vertexGeometry rows09 blocks09 5 = true := by decide +kernel
theorem cert09_ordinary05 : ordinaryGeometry ordinary04 rows09 counts09 5 = true := by decide +kernel
theorem cert09_vertex06 : vertexGeometry rows09 blocks09 6 = true := by decide +kernel
theorem cert09_ordinary06 : ordinaryGeometry ordinary04 rows09 counts09 6 = true := by decide +kernel
theorem cert09_vertex07 : vertexGeometry rows09 blocks09 7 = true := by decide +kernel
theorem cert09_ordinary07 : ordinaryGeometry ordinary04 rows09 counts09 7 = true := by decide +kernel
theorem cert09_vertex08 : vertexGeometry rows09 blocks09 8 = true := by decide +kernel
theorem cert09_ordinary08 : ordinaryGeometry ordinary04 rows09 counts09 8 = true := by decide +kernel
theorem cert09_vertex09 : vertexGeometry rows09 blocks09 9 = true := by decide +kernel
theorem cert09_ordinary09 : ordinaryGeometry ordinary04 rows09 counts09 9 = true := by decide +kernel
theorem cert09_vertex10 : vertexGeometry rows09 blocks09 10 = true := by decide +kernel
theorem cert09_ordinary10 : ordinaryGeometry ordinary04 rows09 counts09 10 = true := by decide +kernel
theorem cert09_vertex11 : vertexGeometry rows09 blocks09 11 = true := by decide +kernel
theorem cert09_ordinary11 : ordinaryGeometry ordinary04 rows09 counts09 11 = true := by decide +kernel
theorem cert09_vertex12 : vertexGeometry rows09 blocks09 12 = true := by decide +kernel
theorem cert09_ordinary12 : ordinaryGeometry ordinary04 rows09 counts09 12 = true := by decide +kernel
theorem cert09_vertex13 : vertexGeometry rows09 blocks09 13 = true := by decide +kernel
theorem cert09_ordinary13 : ordinaryGeometry ordinary04 rows09 counts09 13 = true := by decide +kernel
theorem cert09_vertex14 : vertexGeometry rows09 blocks09 14 = true := by decide +kernel
theorem cert09_ordinary14 : ordinaryGeometry ordinary04 rows09 counts09 14 = true := by decide +kernel
theorem cert09_vertex15 : vertexGeometry rows09 blocks09 15 = true := by decide +kernel
theorem cert09_ordinary15 : ordinaryGeometry ordinary04 rows09 counts09 15 = true := by decide +kernel
theorem cert09_vertex16 : vertexGeometry rows09 blocks09 16 = true := by decide +kernel
theorem cert09_ordinary16 : ordinaryGeometry ordinary04 rows09 counts09 16 = true := by decide +kernel
theorem cert09_vertex17 : vertexGeometry rows09 blocks09 17 = true := by decide +kernel
theorem cert09_ordinary17 : ordinaryGeometry ordinary04 rows09 counts09 17 = true := by decide +kernel

def verified09 : Prop :=
    dimensions ordinary04 rows09 blocks09 counts09 = true ∧
    vertexGeometry rows09 blocks09 0 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 0 = true ∧
    vertexGeometry rows09 blocks09 1 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 1 = true ∧
    vertexGeometry rows09 blocks09 2 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 2 = true ∧
    vertexGeometry rows09 blocks09 3 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 3 = true ∧
    vertexGeometry rows09 blocks09 4 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 4 = true ∧
    vertexGeometry rows09 blocks09 5 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 5 = true ∧
    vertexGeometry rows09 blocks09 6 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 6 = true ∧
    vertexGeometry rows09 blocks09 7 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 7 = true ∧
    vertexGeometry rows09 blocks09 8 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 8 = true ∧
    vertexGeometry rows09 blocks09 9 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 9 = true ∧
    vertexGeometry rows09 blocks09 10 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 10 = true ∧
    vertexGeometry rows09 blocks09 11 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 11 = true ∧
    vertexGeometry rows09 blocks09 12 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 12 = true ∧
    vertexGeometry rows09 blocks09 13 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 13 = true ∧
    vertexGeometry rows09 blocks09 14 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 14 = true ∧
    vertexGeometry rows09 blocks09 15 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 15 = true ∧
    vertexGeometry rows09 blocks09 16 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 16 = true ∧
    vertexGeometry rows09 blocks09 17 = true ∧
    ordinaryGeometry ordinary04 rows09 counts09 17 = true
theorem valid09 : verified09 :=
  ⟨cert09_dim, cert09_vertex00, cert09_ordinary00, cert09_vertex01, cert09_ordinary01, cert09_vertex02, cert09_ordinary02, cert09_vertex03, cert09_ordinary03, cert09_vertex04, cert09_ordinary04, cert09_vertex05, cert09_ordinary05, cert09_vertex06, cert09_ordinary06, cert09_vertex07, cert09_ordinary07, cert09_vertex08, cert09_ordinary08, cert09_vertex09, cert09_ordinary09, cert09_vertex10, cert09_ordinary10, cert09_vertex11, cert09_ordinary11, cert09_vertex12, cert09_ordinary12, cert09_vertex13, cert09_ordinary13, cert09_vertex14, cert09_ordinary14, cert09_vertex15, cert09_ordinary15, cert09_vertex16, cert09_ordinary16, cert09_vertex17, cert09_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid09
