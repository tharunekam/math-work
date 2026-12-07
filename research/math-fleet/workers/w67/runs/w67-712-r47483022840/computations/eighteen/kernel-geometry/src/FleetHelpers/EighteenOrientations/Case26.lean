prelude
import FleetHelpers.EighteenOrientations.Model13
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows26 : Word := #[82040, 82040, 82040, 8064, 8064, 213080, 8064, 229383, 212999, 7584, 172039, 172039, 172039, 504, 16000, 16760, 48640, 41479]
def blocks26 : Word := #[41479, 213080, 7584]
def counts26 : Word := #[81, 75, 69, 51, 45, 39, 33, 26, 26, 13, 10, 7, 4, 4, 2, 1, 0, 0]
theorem cert26_dim : dimensions ordinary13 rows26 blocks26 counts26 = true := by decide +kernel
theorem cert26_vertex00 : vertexGeometry rows26 blocks26 0 = true := by decide +kernel
theorem cert26_ordinary00 : ordinaryGeometry ordinary13 rows26 counts26 0 = true := by decide +kernel
theorem cert26_vertex01 : vertexGeometry rows26 blocks26 1 = true := by decide +kernel
theorem cert26_ordinary01 : ordinaryGeometry ordinary13 rows26 counts26 1 = true := by decide +kernel
theorem cert26_vertex02 : vertexGeometry rows26 blocks26 2 = true := by decide +kernel
theorem cert26_ordinary02 : ordinaryGeometry ordinary13 rows26 counts26 2 = true := by decide +kernel
theorem cert26_vertex03 : vertexGeometry rows26 blocks26 3 = true := by decide +kernel
theorem cert26_ordinary03 : ordinaryGeometry ordinary13 rows26 counts26 3 = true := by decide +kernel
theorem cert26_vertex04 : vertexGeometry rows26 blocks26 4 = true := by decide +kernel
theorem cert26_ordinary04 : ordinaryGeometry ordinary13 rows26 counts26 4 = true := by decide +kernel
theorem cert26_vertex05 : vertexGeometry rows26 blocks26 5 = true := by decide +kernel
theorem cert26_ordinary05 : ordinaryGeometry ordinary13 rows26 counts26 5 = true := by decide +kernel
theorem cert26_vertex06 : vertexGeometry rows26 blocks26 6 = true := by decide +kernel
theorem cert26_ordinary06 : ordinaryGeometry ordinary13 rows26 counts26 6 = true := by decide +kernel
theorem cert26_vertex07 : vertexGeometry rows26 blocks26 7 = true := by decide +kernel
theorem cert26_ordinary07 : ordinaryGeometry ordinary13 rows26 counts26 7 = true := by decide +kernel
theorem cert26_vertex08 : vertexGeometry rows26 blocks26 8 = true := by decide +kernel
theorem cert26_ordinary08 : ordinaryGeometry ordinary13 rows26 counts26 8 = true := by decide +kernel
theorem cert26_vertex09 : vertexGeometry rows26 blocks26 9 = true := by decide +kernel
theorem cert26_ordinary09 : ordinaryGeometry ordinary13 rows26 counts26 9 = true := by decide +kernel
theorem cert26_vertex10 : vertexGeometry rows26 blocks26 10 = true := by decide +kernel
theorem cert26_ordinary10 : ordinaryGeometry ordinary13 rows26 counts26 10 = true := by decide +kernel
theorem cert26_vertex11 : vertexGeometry rows26 blocks26 11 = true := by decide +kernel
theorem cert26_ordinary11 : ordinaryGeometry ordinary13 rows26 counts26 11 = true := by decide +kernel
theorem cert26_vertex12 : vertexGeometry rows26 blocks26 12 = true := by decide +kernel
theorem cert26_ordinary12 : ordinaryGeometry ordinary13 rows26 counts26 12 = true := by decide +kernel
theorem cert26_vertex13 : vertexGeometry rows26 blocks26 13 = true := by decide +kernel
theorem cert26_ordinary13 : ordinaryGeometry ordinary13 rows26 counts26 13 = true := by decide +kernel
theorem cert26_vertex14 : vertexGeometry rows26 blocks26 14 = true := by decide +kernel
theorem cert26_ordinary14 : ordinaryGeometry ordinary13 rows26 counts26 14 = true := by decide +kernel
theorem cert26_vertex15 : vertexGeometry rows26 blocks26 15 = true := by decide +kernel
theorem cert26_ordinary15 : ordinaryGeometry ordinary13 rows26 counts26 15 = true := by decide +kernel
theorem cert26_vertex16 : vertexGeometry rows26 blocks26 16 = true := by decide +kernel
theorem cert26_ordinary16 : ordinaryGeometry ordinary13 rows26 counts26 16 = true := by decide +kernel
theorem cert26_vertex17 : vertexGeometry rows26 blocks26 17 = true := by decide +kernel
theorem cert26_ordinary17 : ordinaryGeometry ordinary13 rows26 counts26 17 = true := by decide +kernel

def verified26 : Prop :=
    dimensions ordinary13 rows26 blocks26 counts26 = true ∧
    vertexGeometry rows26 blocks26 0 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 0 = true ∧
    vertexGeometry rows26 blocks26 1 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 1 = true ∧
    vertexGeometry rows26 blocks26 2 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 2 = true ∧
    vertexGeometry rows26 blocks26 3 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 3 = true ∧
    vertexGeometry rows26 blocks26 4 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 4 = true ∧
    vertexGeometry rows26 blocks26 5 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 5 = true ∧
    vertexGeometry rows26 blocks26 6 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 6 = true ∧
    vertexGeometry rows26 blocks26 7 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 7 = true ∧
    vertexGeometry rows26 blocks26 8 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 8 = true ∧
    vertexGeometry rows26 blocks26 9 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 9 = true ∧
    vertexGeometry rows26 blocks26 10 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 10 = true ∧
    vertexGeometry rows26 blocks26 11 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 11 = true ∧
    vertexGeometry rows26 blocks26 12 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 12 = true ∧
    vertexGeometry rows26 blocks26 13 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 13 = true ∧
    vertexGeometry rows26 blocks26 14 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 14 = true ∧
    vertexGeometry rows26 blocks26 15 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 15 = true ∧
    vertexGeometry rows26 blocks26 16 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 16 = true ∧
    vertexGeometry rows26 blocks26 17 = true ∧
    ordinaryGeometry ordinary13 rows26 counts26 17 = true
theorem valid26 : verified26 :=
  ⟨cert26_dim, cert26_vertex00, cert26_ordinary00, cert26_vertex01, cert26_ordinary01, cert26_vertex02, cert26_ordinary02, cert26_vertex03, cert26_ordinary03, cert26_vertex04, cert26_ordinary04, cert26_vertex05, cert26_ordinary05, cert26_vertex06, cert26_ordinary06, cert26_vertex07, cert26_ordinary07, cert26_vertex08, cert26_ordinary08, cert26_vertex09, cert26_ordinary09, cert26_vertex10, cert26_ordinary10, cert26_vertex11, cert26_ordinary11, cert26_vertex12, cert26_ordinary12, cert26_vertex13, cert26_ordinary13, cert26_vertex14, cert26_ordinary14, cert26_vertex15, cert26_ordinary15, cert26_vertex16, cert26_ordinary16, cert26_vertex17, cert26_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid26
