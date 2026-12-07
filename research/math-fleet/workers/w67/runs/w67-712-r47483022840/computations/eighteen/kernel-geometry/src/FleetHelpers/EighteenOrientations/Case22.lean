prelude
import FleetHelpers.EighteenOrientations.Model11
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows22 : Word := #[504, 230913, 230913, 100224, 100224, 24606, 99232, 30726, 30726, 146433, 98784, 126, 126, 16478, 138753, 161793, 161793, 504]
def blocks22 : Word := #[146433, 16478, 99232]
def counts22 : Word := #[81, 70, 65, 56, 50, 40, 38, 29, 25, 13, 11, 2, 2, 2, 1, 1, 0, 0]
theorem cert22_dim : dimensions ordinary11 rows22 blocks22 counts22 = true := by decide +kernel
theorem cert22_vertex00 : vertexGeometry rows22 blocks22 0 = true := by decide +kernel
theorem cert22_ordinary00 : ordinaryGeometry ordinary11 rows22 counts22 0 = true := by decide +kernel
theorem cert22_vertex01 : vertexGeometry rows22 blocks22 1 = true := by decide +kernel
theorem cert22_ordinary01 : ordinaryGeometry ordinary11 rows22 counts22 1 = true := by decide +kernel
theorem cert22_vertex02 : vertexGeometry rows22 blocks22 2 = true := by decide +kernel
theorem cert22_ordinary02 : ordinaryGeometry ordinary11 rows22 counts22 2 = true := by decide +kernel
theorem cert22_vertex03 : vertexGeometry rows22 blocks22 3 = true := by decide +kernel
theorem cert22_ordinary03 : ordinaryGeometry ordinary11 rows22 counts22 3 = true := by decide +kernel
theorem cert22_vertex04 : vertexGeometry rows22 blocks22 4 = true := by decide +kernel
theorem cert22_ordinary04 : ordinaryGeometry ordinary11 rows22 counts22 4 = true := by decide +kernel
theorem cert22_vertex05 : vertexGeometry rows22 blocks22 5 = true := by decide +kernel
theorem cert22_ordinary05 : ordinaryGeometry ordinary11 rows22 counts22 5 = true := by decide +kernel
theorem cert22_vertex06 : vertexGeometry rows22 blocks22 6 = true := by decide +kernel
theorem cert22_ordinary06 : ordinaryGeometry ordinary11 rows22 counts22 6 = true := by decide +kernel
theorem cert22_vertex07 : vertexGeometry rows22 blocks22 7 = true := by decide +kernel
theorem cert22_ordinary07 : ordinaryGeometry ordinary11 rows22 counts22 7 = true := by decide +kernel
theorem cert22_vertex08 : vertexGeometry rows22 blocks22 8 = true := by decide +kernel
theorem cert22_ordinary08 : ordinaryGeometry ordinary11 rows22 counts22 8 = true := by decide +kernel
theorem cert22_vertex09 : vertexGeometry rows22 blocks22 9 = true := by decide +kernel
theorem cert22_ordinary09 : ordinaryGeometry ordinary11 rows22 counts22 9 = true := by decide +kernel
theorem cert22_vertex10 : vertexGeometry rows22 blocks22 10 = true := by decide +kernel
theorem cert22_ordinary10 : ordinaryGeometry ordinary11 rows22 counts22 10 = true := by decide +kernel
theorem cert22_vertex11 : vertexGeometry rows22 blocks22 11 = true := by decide +kernel
theorem cert22_ordinary11 : ordinaryGeometry ordinary11 rows22 counts22 11 = true := by decide +kernel
theorem cert22_vertex12 : vertexGeometry rows22 blocks22 12 = true := by decide +kernel
theorem cert22_ordinary12 : ordinaryGeometry ordinary11 rows22 counts22 12 = true := by decide +kernel
theorem cert22_vertex13 : vertexGeometry rows22 blocks22 13 = true := by decide +kernel
theorem cert22_ordinary13 : ordinaryGeometry ordinary11 rows22 counts22 13 = true := by decide +kernel
theorem cert22_vertex14 : vertexGeometry rows22 blocks22 14 = true := by decide +kernel
theorem cert22_ordinary14 : ordinaryGeometry ordinary11 rows22 counts22 14 = true := by decide +kernel
theorem cert22_vertex15 : vertexGeometry rows22 blocks22 15 = true := by decide +kernel
theorem cert22_ordinary15 : ordinaryGeometry ordinary11 rows22 counts22 15 = true := by decide +kernel
theorem cert22_vertex16 : vertexGeometry rows22 blocks22 16 = true := by decide +kernel
theorem cert22_ordinary16 : ordinaryGeometry ordinary11 rows22 counts22 16 = true := by decide +kernel
theorem cert22_vertex17 : vertexGeometry rows22 blocks22 17 = true := by decide +kernel
theorem cert22_ordinary17 : ordinaryGeometry ordinary11 rows22 counts22 17 = true := by decide +kernel

def verified22 : Prop :=
    dimensions ordinary11 rows22 blocks22 counts22 = true ∧
    vertexGeometry rows22 blocks22 0 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 0 = true ∧
    vertexGeometry rows22 blocks22 1 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 1 = true ∧
    vertexGeometry rows22 blocks22 2 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 2 = true ∧
    vertexGeometry rows22 blocks22 3 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 3 = true ∧
    vertexGeometry rows22 blocks22 4 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 4 = true ∧
    vertexGeometry rows22 blocks22 5 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 5 = true ∧
    vertexGeometry rows22 blocks22 6 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 6 = true ∧
    vertexGeometry rows22 blocks22 7 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 7 = true ∧
    vertexGeometry rows22 blocks22 8 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 8 = true ∧
    vertexGeometry rows22 blocks22 9 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 9 = true ∧
    vertexGeometry rows22 blocks22 10 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 10 = true ∧
    vertexGeometry rows22 blocks22 11 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 11 = true ∧
    vertexGeometry rows22 blocks22 12 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 12 = true ∧
    vertexGeometry rows22 blocks22 13 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 13 = true ∧
    vertexGeometry rows22 blocks22 14 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 14 = true ∧
    vertexGeometry rows22 blocks22 15 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 15 = true ∧
    vertexGeometry rows22 blocks22 16 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 16 = true ∧
    vertexGeometry rows22 blocks22 17 = true ∧
    ordinaryGeometry ordinary11 rows22 counts22 17 = true
theorem valid22 : verified22 :=
  ⟨cert22_dim, cert22_vertex00, cert22_ordinary00, cert22_vertex01, cert22_ordinary01, cert22_vertex02, cert22_ordinary02, cert22_vertex03, cert22_ordinary03, cert22_vertex04, cert22_ordinary04, cert22_vertex05, cert22_ordinary05, cert22_vertex06, cert22_ordinary06, cert22_vertex07, cert22_ordinary07, cert22_vertex08, cert22_ordinary08, cert22_vertex09, cert22_ordinary09, cert22_vertex10, cert22_ordinary10, cert22_vertex11, cert22_ordinary11, cert22_vertex12, cert22_ordinary12, cert22_vertex13, cert22_ordinary13, cert22_vertex14, cert22_ordinary14, cert22_vertex15, cert22_ordinary15, cert22_vertex16, cert22_ordinary16, cert22_vertex17, cert22_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid22
