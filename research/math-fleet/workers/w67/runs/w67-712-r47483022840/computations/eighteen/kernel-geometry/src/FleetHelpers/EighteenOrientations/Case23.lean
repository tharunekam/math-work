prelude
import FleetHelpers.EighteenOrientations.Model11
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows23 : Word := #[504, 230913, 230913, 100224, 100224, 24606, 24606, 30726, 30726, 98784, 98784, 126, 126, 138753, 138753, 161793, 161793, 504]
def blocks23 : Word := #[138753, 24606, 98784]
def counts23 : Word := #[81, 70, 65, 56, 50, 40, 38, 29, 25, 13, 11, 2, 2, 2, 1, 1, 0, 0]
theorem cert23_dim : dimensions ordinary11 rows23 blocks23 counts23 = true := by decide +kernel
theorem cert23_vertex00 : vertexGeometry rows23 blocks23 0 = true := by decide +kernel
theorem cert23_ordinary00 : ordinaryGeometry ordinary11 rows23 counts23 0 = true := by decide +kernel
theorem cert23_vertex01 : vertexGeometry rows23 blocks23 1 = true := by decide +kernel
theorem cert23_ordinary01 : ordinaryGeometry ordinary11 rows23 counts23 1 = true := by decide +kernel
theorem cert23_vertex02 : vertexGeometry rows23 blocks23 2 = true := by decide +kernel
theorem cert23_ordinary02 : ordinaryGeometry ordinary11 rows23 counts23 2 = true := by decide +kernel
theorem cert23_vertex03 : vertexGeometry rows23 blocks23 3 = true := by decide +kernel
theorem cert23_ordinary03 : ordinaryGeometry ordinary11 rows23 counts23 3 = true := by decide +kernel
theorem cert23_vertex04 : vertexGeometry rows23 blocks23 4 = true := by decide +kernel
theorem cert23_ordinary04 : ordinaryGeometry ordinary11 rows23 counts23 4 = true := by decide +kernel
theorem cert23_vertex05 : vertexGeometry rows23 blocks23 5 = true := by decide +kernel
theorem cert23_ordinary05 : ordinaryGeometry ordinary11 rows23 counts23 5 = true := by decide +kernel
theorem cert23_vertex06 : vertexGeometry rows23 blocks23 6 = true := by decide +kernel
theorem cert23_ordinary06 : ordinaryGeometry ordinary11 rows23 counts23 6 = true := by decide +kernel
theorem cert23_vertex07 : vertexGeometry rows23 blocks23 7 = true := by decide +kernel
theorem cert23_ordinary07 : ordinaryGeometry ordinary11 rows23 counts23 7 = true := by decide +kernel
theorem cert23_vertex08 : vertexGeometry rows23 blocks23 8 = true := by decide +kernel
theorem cert23_ordinary08 : ordinaryGeometry ordinary11 rows23 counts23 8 = true := by decide +kernel
theorem cert23_vertex09 : vertexGeometry rows23 blocks23 9 = true := by decide +kernel
theorem cert23_ordinary09 : ordinaryGeometry ordinary11 rows23 counts23 9 = true := by decide +kernel
theorem cert23_vertex10 : vertexGeometry rows23 blocks23 10 = true := by decide +kernel
theorem cert23_ordinary10 : ordinaryGeometry ordinary11 rows23 counts23 10 = true := by decide +kernel
theorem cert23_vertex11 : vertexGeometry rows23 blocks23 11 = true := by decide +kernel
theorem cert23_ordinary11 : ordinaryGeometry ordinary11 rows23 counts23 11 = true := by decide +kernel
theorem cert23_vertex12 : vertexGeometry rows23 blocks23 12 = true := by decide +kernel
theorem cert23_ordinary12 : ordinaryGeometry ordinary11 rows23 counts23 12 = true := by decide +kernel
theorem cert23_vertex13 : vertexGeometry rows23 blocks23 13 = true := by decide +kernel
theorem cert23_ordinary13 : ordinaryGeometry ordinary11 rows23 counts23 13 = true := by decide +kernel
theorem cert23_vertex14 : vertexGeometry rows23 blocks23 14 = true := by decide +kernel
theorem cert23_ordinary14 : ordinaryGeometry ordinary11 rows23 counts23 14 = true := by decide +kernel
theorem cert23_vertex15 : vertexGeometry rows23 blocks23 15 = true := by decide +kernel
theorem cert23_ordinary15 : ordinaryGeometry ordinary11 rows23 counts23 15 = true := by decide +kernel
theorem cert23_vertex16 : vertexGeometry rows23 blocks23 16 = true := by decide +kernel
theorem cert23_ordinary16 : ordinaryGeometry ordinary11 rows23 counts23 16 = true := by decide +kernel
theorem cert23_vertex17 : vertexGeometry rows23 blocks23 17 = true := by decide +kernel
theorem cert23_ordinary17 : ordinaryGeometry ordinary11 rows23 counts23 17 = true := by decide +kernel

def verified23 : Prop :=
    dimensions ordinary11 rows23 blocks23 counts23 = true ∧
    vertexGeometry rows23 blocks23 0 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 0 = true ∧
    vertexGeometry rows23 blocks23 1 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 1 = true ∧
    vertexGeometry rows23 blocks23 2 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 2 = true ∧
    vertexGeometry rows23 blocks23 3 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 3 = true ∧
    vertexGeometry rows23 blocks23 4 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 4 = true ∧
    vertexGeometry rows23 blocks23 5 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 5 = true ∧
    vertexGeometry rows23 blocks23 6 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 6 = true ∧
    vertexGeometry rows23 blocks23 7 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 7 = true ∧
    vertexGeometry rows23 blocks23 8 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 8 = true ∧
    vertexGeometry rows23 blocks23 9 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 9 = true ∧
    vertexGeometry rows23 blocks23 10 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 10 = true ∧
    vertexGeometry rows23 blocks23 11 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 11 = true ∧
    vertexGeometry rows23 blocks23 12 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 12 = true ∧
    vertexGeometry rows23 blocks23 13 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 13 = true ∧
    vertexGeometry rows23 blocks23 14 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 14 = true ∧
    vertexGeometry rows23 blocks23 15 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 15 = true ∧
    vertexGeometry rows23 blocks23 16 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 16 = true ∧
    vertexGeometry rows23 blocks23 17 = true ∧
    ordinaryGeometry ordinary11 rows23 counts23 17 = true
theorem valid23 : verified23 :=
  ⟨cert23_dim, cert23_vertex00, cert23_ordinary00, cert23_vertex01, cert23_ordinary01, cert23_vertex02, cert23_ordinary02, cert23_vertex03, cert23_ordinary03, cert23_vertex04, cert23_ordinary04, cert23_vertex05, cert23_ordinary05, cert23_vertex06, cert23_ordinary06, cert23_vertex07, cert23_ordinary07, cert23_vertex08, cert23_ordinary08, cert23_vertex09, cert23_ordinary09, cert23_vertex10, cert23_ordinary10, cert23_vertex11, cert23_ordinary11, cert23_vertex12, cert23_ordinary12, cert23_vertex13, cert23_ordinary13, cert23_vertex14, cert23_ordinary14, cert23_vertex15, cert23_ordinary15, cert23_vertex16, cert23_ordinary16, cert23_vertex17, cert23_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid23
