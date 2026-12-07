prelude
import FleetHelpers.EighteenOrientations.Model06
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows13 : Word := #[4592, 138753, 142849, 142849, 114702, 114702, 7728, 7728, 7728, 253953, 253953, 253953, 122892, 498, 462, 462, 462, 4592]
def blocks13 : Word := #[253953, 462, 7728]
def counts13 : Word := #[81, 70, 64, 59, 41, 38, 37, 33, 29, 15, 10, 5, 4, 0, 0, 0, 0, 0]
theorem cert13_dim : dimensions ordinary06 rows13 blocks13 counts13 = true := by decide +kernel
theorem cert13_vertex00 : vertexGeometry rows13 blocks13 0 = true := by decide +kernel
theorem cert13_ordinary00 : ordinaryGeometry ordinary06 rows13 counts13 0 = true := by decide +kernel
theorem cert13_vertex01 : vertexGeometry rows13 blocks13 1 = true := by decide +kernel
theorem cert13_ordinary01 : ordinaryGeometry ordinary06 rows13 counts13 1 = true := by decide +kernel
theorem cert13_vertex02 : vertexGeometry rows13 blocks13 2 = true := by decide +kernel
theorem cert13_ordinary02 : ordinaryGeometry ordinary06 rows13 counts13 2 = true := by decide +kernel
theorem cert13_vertex03 : vertexGeometry rows13 blocks13 3 = true := by decide +kernel
theorem cert13_ordinary03 : ordinaryGeometry ordinary06 rows13 counts13 3 = true := by decide +kernel
theorem cert13_vertex04 : vertexGeometry rows13 blocks13 4 = true := by decide +kernel
theorem cert13_ordinary04 : ordinaryGeometry ordinary06 rows13 counts13 4 = true := by decide +kernel
theorem cert13_vertex05 : vertexGeometry rows13 blocks13 5 = true := by decide +kernel
theorem cert13_ordinary05 : ordinaryGeometry ordinary06 rows13 counts13 5 = true := by decide +kernel
theorem cert13_vertex06 : vertexGeometry rows13 blocks13 6 = true := by decide +kernel
theorem cert13_ordinary06 : ordinaryGeometry ordinary06 rows13 counts13 6 = true := by decide +kernel
theorem cert13_vertex07 : vertexGeometry rows13 blocks13 7 = true := by decide +kernel
theorem cert13_ordinary07 : ordinaryGeometry ordinary06 rows13 counts13 7 = true := by decide +kernel
theorem cert13_vertex08 : vertexGeometry rows13 blocks13 8 = true := by decide +kernel
theorem cert13_ordinary08 : ordinaryGeometry ordinary06 rows13 counts13 8 = true := by decide +kernel
theorem cert13_vertex09 : vertexGeometry rows13 blocks13 9 = true := by decide +kernel
theorem cert13_ordinary09 : ordinaryGeometry ordinary06 rows13 counts13 9 = true := by decide +kernel
theorem cert13_vertex10 : vertexGeometry rows13 blocks13 10 = true := by decide +kernel
theorem cert13_ordinary10 : ordinaryGeometry ordinary06 rows13 counts13 10 = true := by decide +kernel
theorem cert13_vertex11 : vertexGeometry rows13 blocks13 11 = true := by decide +kernel
theorem cert13_ordinary11 : ordinaryGeometry ordinary06 rows13 counts13 11 = true := by decide +kernel
theorem cert13_vertex12 : vertexGeometry rows13 blocks13 12 = true := by decide +kernel
theorem cert13_ordinary12 : ordinaryGeometry ordinary06 rows13 counts13 12 = true := by decide +kernel
theorem cert13_vertex13 : vertexGeometry rows13 blocks13 13 = true := by decide +kernel
theorem cert13_ordinary13 : ordinaryGeometry ordinary06 rows13 counts13 13 = true := by decide +kernel
theorem cert13_vertex14 : vertexGeometry rows13 blocks13 14 = true := by decide +kernel
theorem cert13_ordinary14 : ordinaryGeometry ordinary06 rows13 counts13 14 = true := by decide +kernel
theorem cert13_vertex15 : vertexGeometry rows13 blocks13 15 = true := by decide +kernel
theorem cert13_ordinary15 : ordinaryGeometry ordinary06 rows13 counts13 15 = true := by decide +kernel
theorem cert13_vertex16 : vertexGeometry rows13 blocks13 16 = true := by decide +kernel
theorem cert13_ordinary16 : ordinaryGeometry ordinary06 rows13 counts13 16 = true := by decide +kernel
theorem cert13_vertex17 : vertexGeometry rows13 blocks13 17 = true := by decide +kernel
theorem cert13_ordinary17 : ordinaryGeometry ordinary06 rows13 counts13 17 = true := by decide +kernel

def verified13 : Prop :=
    dimensions ordinary06 rows13 blocks13 counts13 = true ∧
    vertexGeometry rows13 blocks13 0 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 0 = true ∧
    vertexGeometry rows13 blocks13 1 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 1 = true ∧
    vertexGeometry rows13 blocks13 2 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 2 = true ∧
    vertexGeometry rows13 blocks13 3 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 3 = true ∧
    vertexGeometry rows13 blocks13 4 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 4 = true ∧
    vertexGeometry rows13 blocks13 5 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 5 = true ∧
    vertexGeometry rows13 blocks13 6 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 6 = true ∧
    vertexGeometry rows13 blocks13 7 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 7 = true ∧
    vertexGeometry rows13 blocks13 8 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 8 = true ∧
    vertexGeometry rows13 blocks13 9 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 9 = true ∧
    vertexGeometry rows13 blocks13 10 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 10 = true ∧
    vertexGeometry rows13 blocks13 11 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 11 = true ∧
    vertexGeometry rows13 blocks13 12 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 12 = true ∧
    vertexGeometry rows13 blocks13 13 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 13 = true ∧
    vertexGeometry rows13 blocks13 14 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 14 = true ∧
    vertexGeometry rows13 blocks13 15 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 15 = true ∧
    vertexGeometry rows13 blocks13 16 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 16 = true ∧
    vertexGeometry rows13 blocks13 17 = true ∧
    ordinaryGeometry ordinary06 rows13 counts13 17 = true
theorem valid13 : verified13 :=
  ⟨cert13_dim, cert13_vertex00, cert13_ordinary00, cert13_vertex01, cert13_ordinary01, cert13_vertex02, cert13_ordinary02, cert13_vertex03, cert13_ordinary03, cert13_vertex04, cert13_ordinary04, cert13_vertex05, cert13_ordinary05, cert13_vertex06, cert13_ordinary06, cert13_vertex07, cert13_ordinary07, cert13_vertex08, cert13_ordinary08, cert13_vertex09, cert13_ordinary09, cert13_vertex10, cert13_ordinary10, cert13_vertex11, cert13_ordinary11, cert13_vertex12, cert13_ordinary12, cert13_vertex13, cert13_ordinary13, cert13_vertex14, cert13_ordinary14, cert13_vertex15, cert13_ordinary15, cert13_vertex16, cert13_ordinary16, cert13_vertex17, cert13_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid13
