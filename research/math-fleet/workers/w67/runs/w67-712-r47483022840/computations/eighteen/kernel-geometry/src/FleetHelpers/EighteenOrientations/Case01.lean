prelude
import FleetHelpers.EighteenOrientations.Model00
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows01 : Word := #[69504, 253953, 253953, 253953, 192513, 192513, 200193, 126, 126, 4158, 4158, 4158, 462, 4032, 4032, 4032, 61488, 69504]
def blocks01 : Word := #[192513, 126, 69504]
def counts01 : Word := #[81, 70, 65, 60, 52, 47, 28, 17, 17, 16, 15, 14, 1, 1, 1, 1, 0, 0]
theorem cert01_dim : dimensions ordinary00 rows01 blocks01 counts01 = true := by decide +kernel
theorem cert01_vertex00 : vertexGeometry rows01 blocks01 0 = true := by decide +kernel
theorem cert01_ordinary00 : ordinaryGeometry ordinary00 rows01 counts01 0 = true := by decide +kernel
theorem cert01_vertex01 : vertexGeometry rows01 blocks01 1 = true := by decide +kernel
theorem cert01_ordinary01 : ordinaryGeometry ordinary00 rows01 counts01 1 = true := by decide +kernel
theorem cert01_vertex02 : vertexGeometry rows01 blocks01 2 = true := by decide +kernel
theorem cert01_ordinary02 : ordinaryGeometry ordinary00 rows01 counts01 2 = true := by decide +kernel
theorem cert01_vertex03 : vertexGeometry rows01 blocks01 3 = true := by decide +kernel
theorem cert01_ordinary03 : ordinaryGeometry ordinary00 rows01 counts01 3 = true := by decide +kernel
theorem cert01_vertex04 : vertexGeometry rows01 blocks01 4 = true := by decide +kernel
theorem cert01_ordinary04 : ordinaryGeometry ordinary00 rows01 counts01 4 = true := by decide +kernel
theorem cert01_vertex05 : vertexGeometry rows01 blocks01 5 = true := by decide +kernel
theorem cert01_ordinary05 : ordinaryGeometry ordinary00 rows01 counts01 5 = true := by decide +kernel
theorem cert01_vertex06 : vertexGeometry rows01 blocks01 6 = true := by decide +kernel
theorem cert01_ordinary06 : ordinaryGeometry ordinary00 rows01 counts01 6 = true := by decide +kernel
theorem cert01_vertex07 : vertexGeometry rows01 blocks01 7 = true := by decide +kernel
theorem cert01_ordinary07 : ordinaryGeometry ordinary00 rows01 counts01 7 = true := by decide +kernel
theorem cert01_vertex08 : vertexGeometry rows01 blocks01 8 = true := by decide +kernel
theorem cert01_ordinary08 : ordinaryGeometry ordinary00 rows01 counts01 8 = true := by decide +kernel
theorem cert01_vertex09 : vertexGeometry rows01 blocks01 9 = true := by decide +kernel
theorem cert01_ordinary09 : ordinaryGeometry ordinary00 rows01 counts01 9 = true := by decide +kernel
theorem cert01_vertex10 : vertexGeometry rows01 blocks01 10 = true := by decide +kernel
theorem cert01_ordinary10 : ordinaryGeometry ordinary00 rows01 counts01 10 = true := by decide +kernel
theorem cert01_vertex11 : vertexGeometry rows01 blocks01 11 = true := by decide +kernel
theorem cert01_ordinary11 : ordinaryGeometry ordinary00 rows01 counts01 11 = true := by decide +kernel
theorem cert01_vertex12 : vertexGeometry rows01 blocks01 12 = true := by decide +kernel
theorem cert01_ordinary12 : ordinaryGeometry ordinary00 rows01 counts01 12 = true := by decide +kernel
theorem cert01_vertex13 : vertexGeometry rows01 blocks01 13 = true := by decide +kernel
theorem cert01_ordinary13 : ordinaryGeometry ordinary00 rows01 counts01 13 = true := by decide +kernel
theorem cert01_vertex14 : vertexGeometry rows01 blocks01 14 = true := by decide +kernel
theorem cert01_ordinary14 : ordinaryGeometry ordinary00 rows01 counts01 14 = true := by decide +kernel
theorem cert01_vertex15 : vertexGeometry rows01 blocks01 15 = true := by decide +kernel
theorem cert01_ordinary15 : ordinaryGeometry ordinary00 rows01 counts01 15 = true := by decide +kernel
theorem cert01_vertex16 : vertexGeometry rows01 blocks01 16 = true := by decide +kernel
theorem cert01_ordinary16 : ordinaryGeometry ordinary00 rows01 counts01 16 = true := by decide +kernel
theorem cert01_vertex17 : vertexGeometry rows01 blocks01 17 = true := by decide +kernel
theorem cert01_ordinary17 : ordinaryGeometry ordinary00 rows01 counts01 17 = true := by decide +kernel

def verified01 : Prop :=
    dimensions ordinary00 rows01 blocks01 counts01 = true ∧
    vertexGeometry rows01 blocks01 0 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 0 = true ∧
    vertexGeometry rows01 blocks01 1 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 1 = true ∧
    vertexGeometry rows01 blocks01 2 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 2 = true ∧
    vertexGeometry rows01 blocks01 3 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 3 = true ∧
    vertexGeometry rows01 blocks01 4 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 4 = true ∧
    vertexGeometry rows01 blocks01 5 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 5 = true ∧
    vertexGeometry rows01 blocks01 6 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 6 = true ∧
    vertexGeometry rows01 blocks01 7 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 7 = true ∧
    vertexGeometry rows01 blocks01 8 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 8 = true ∧
    vertexGeometry rows01 blocks01 9 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 9 = true ∧
    vertexGeometry rows01 blocks01 10 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 10 = true ∧
    vertexGeometry rows01 blocks01 11 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 11 = true ∧
    vertexGeometry rows01 blocks01 12 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 12 = true ∧
    vertexGeometry rows01 blocks01 13 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 13 = true ∧
    vertexGeometry rows01 blocks01 14 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 14 = true ∧
    vertexGeometry rows01 blocks01 15 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 15 = true ∧
    vertexGeometry rows01 blocks01 16 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 16 = true ∧
    vertexGeometry rows01 blocks01 17 = true ∧
    ordinaryGeometry ordinary00 rows01 counts01 17 = true
theorem valid01 : verified01 :=
  ⟨cert01_dim, cert01_vertex00, cert01_ordinary00, cert01_vertex01, cert01_ordinary01, cert01_vertex02, cert01_ordinary02, cert01_vertex03, cert01_ordinary03, cert01_vertex04, cert01_ordinary04, cert01_vertex05, cert01_ordinary05, cert01_vertex06, cert01_ordinary06, cert01_vertex07, cert01_ordinary07, cert01_vertex08, cert01_ordinary08, cert01_vertex09, cert01_ordinary09, cert01_vertex10, cert01_ordinary10, cert01_vertex11, cert01_ordinary11, cert01_vertex12, cert01_ordinary12, cert01_vertex13, cert01_ordinary13, cert01_vertex14, cert01_ordinary14, cert01_vertex15, cert01_ordinary15, cert01_vertex16, cert01_ordinary16, cert01_vertex17, cert01_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid01
