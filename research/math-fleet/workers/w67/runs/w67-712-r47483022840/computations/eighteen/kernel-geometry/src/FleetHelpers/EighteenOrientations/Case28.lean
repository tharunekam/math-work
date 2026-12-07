prelude
import FleetHelpers.EighteenOrientations.Model14
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows28 : Word := #[2016, 133149, 2016, 2016, 2016, 1986, 129024, 129024, 129024, 129024, 129024, 127008, 131103, 131103, 131103, 131103, 131103, 2016]
def blocks28 : Word := #[133149, 1986, 127008]
def counts28 : Word := #[81, 75, 69, 63, 57, 36, 30, 24, 18, 12, 6, 5, 4, 3, 2, 1, 0, 0]
theorem cert28_dim : dimensions ordinary14 rows28 blocks28 counts28 = true := by decide +kernel
theorem cert28_vertex00 : vertexGeometry rows28 blocks28 0 = true := by decide +kernel
theorem cert28_ordinary00 : ordinaryGeometry ordinary14 rows28 counts28 0 = true := by decide +kernel
theorem cert28_vertex01 : vertexGeometry rows28 blocks28 1 = true := by decide +kernel
theorem cert28_ordinary01 : ordinaryGeometry ordinary14 rows28 counts28 1 = true := by decide +kernel
theorem cert28_vertex02 : vertexGeometry rows28 blocks28 2 = true := by decide +kernel
theorem cert28_ordinary02 : ordinaryGeometry ordinary14 rows28 counts28 2 = true := by decide +kernel
theorem cert28_vertex03 : vertexGeometry rows28 blocks28 3 = true := by decide +kernel
theorem cert28_ordinary03 : ordinaryGeometry ordinary14 rows28 counts28 3 = true := by decide +kernel
theorem cert28_vertex04 : vertexGeometry rows28 blocks28 4 = true := by decide +kernel
theorem cert28_ordinary04 : ordinaryGeometry ordinary14 rows28 counts28 4 = true := by decide +kernel
theorem cert28_vertex05 : vertexGeometry rows28 blocks28 5 = true := by decide +kernel
theorem cert28_ordinary05 : ordinaryGeometry ordinary14 rows28 counts28 5 = true := by decide +kernel
theorem cert28_vertex06 : vertexGeometry rows28 blocks28 6 = true := by decide +kernel
theorem cert28_ordinary06 : ordinaryGeometry ordinary14 rows28 counts28 6 = true := by decide +kernel
theorem cert28_vertex07 : vertexGeometry rows28 blocks28 7 = true := by decide +kernel
theorem cert28_ordinary07 : ordinaryGeometry ordinary14 rows28 counts28 7 = true := by decide +kernel
theorem cert28_vertex08 : vertexGeometry rows28 blocks28 8 = true := by decide +kernel
theorem cert28_ordinary08 : ordinaryGeometry ordinary14 rows28 counts28 8 = true := by decide +kernel
theorem cert28_vertex09 : vertexGeometry rows28 blocks28 9 = true := by decide +kernel
theorem cert28_ordinary09 : ordinaryGeometry ordinary14 rows28 counts28 9 = true := by decide +kernel
theorem cert28_vertex10 : vertexGeometry rows28 blocks28 10 = true := by decide +kernel
theorem cert28_ordinary10 : ordinaryGeometry ordinary14 rows28 counts28 10 = true := by decide +kernel
theorem cert28_vertex11 : vertexGeometry rows28 blocks28 11 = true := by decide +kernel
theorem cert28_ordinary11 : ordinaryGeometry ordinary14 rows28 counts28 11 = true := by decide +kernel
theorem cert28_vertex12 : vertexGeometry rows28 blocks28 12 = true := by decide +kernel
theorem cert28_ordinary12 : ordinaryGeometry ordinary14 rows28 counts28 12 = true := by decide +kernel
theorem cert28_vertex13 : vertexGeometry rows28 blocks28 13 = true := by decide +kernel
theorem cert28_ordinary13 : ordinaryGeometry ordinary14 rows28 counts28 13 = true := by decide +kernel
theorem cert28_vertex14 : vertexGeometry rows28 blocks28 14 = true := by decide +kernel
theorem cert28_ordinary14 : ordinaryGeometry ordinary14 rows28 counts28 14 = true := by decide +kernel
theorem cert28_vertex15 : vertexGeometry rows28 blocks28 15 = true := by decide +kernel
theorem cert28_ordinary15 : ordinaryGeometry ordinary14 rows28 counts28 15 = true := by decide +kernel
theorem cert28_vertex16 : vertexGeometry rows28 blocks28 16 = true := by decide +kernel
theorem cert28_ordinary16 : ordinaryGeometry ordinary14 rows28 counts28 16 = true := by decide +kernel
theorem cert28_vertex17 : vertexGeometry rows28 blocks28 17 = true := by decide +kernel
theorem cert28_ordinary17 : ordinaryGeometry ordinary14 rows28 counts28 17 = true := by decide +kernel

def verified28 : Prop :=
    dimensions ordinary14 rows28 blocks28 counts28 = true ∧
    vertexGeometry rows28 blocks28 0 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 0 = true ∧
    vertexGeometry rows28 blocks28 1 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 1 = true ∧
    vertexGeometry rows28 blocks28 2 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 2 = true ∧
    vertexGeometry rows28 blocks28 3 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 3 = true ∧
    vertexGeometry rows28 blocks28 4 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 4 = true ∧
    vertexGeometry rows28 blocks28 5 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 5 = true ∧
    vertexGeometry rows28 blocks28 6 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 6 = true ∧
    vertexGeometry rows28 blocks28 7 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 7 = true ∧
    vertexGeometry rows28 blocks28 8 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 8 = true ∧
    vertexGeometry rows28 blocks28 9 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 9 = true ∧
    vertexGeometry rows28 blocks28 10 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 10 = true ∧
    vertexGeometry rows28 blocks28 11 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 11 = true ∧
    vertexGeometry rows28 blocks28 12 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 12 = true ∧
    vertexGeometry rows28 blocks28 13 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 13 = true ∧
    vertexGeometry rows28 blocks28 14 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 14 = true ∧
    vertexGeometry rows28 blocks28 15 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 15 = true ∧
    vertexGeometry rows28 blocks28 16 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 16 = true ∧
    vertexGeometry rows28 blocks28 17 = true ∧
    ordinaryGeometry ordinary14 rows28 counts28 17 = true
theorem valid28 : verified28 :=
  ⟨cert28_dim, cert28_vertex00, cert28_ordinary00, cert28_vertex01, cert28_ordinary01, cert28_vertex02, cert28_ordinary02, cert28_vertex03, cert28_ordinary03, cert28_vertex04, cert28_ordinary04, cert28_vertex05, cert28_ordinary05, cert28_vertex06, cert28_ordinary06, cert28_vertex07, cert28_ordinary07, cert28_vertex08, cert28_ordinary08, cert28_vertex09, cert28_ordinary09, cert28_vertex10, cert28_ordinary10, cert28_vertex11, cert28_ordinary11, cert28_vertex12, cert28_ordinary12, cert28_vertex13, cert28_ordinary13, cert28_vertex14, cert28_ordinary14, cert28_vertex15, cert28_ordinary15, cert28_vertex16, cert28_ordinary16, cert28_vertex17, cert28_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid28
