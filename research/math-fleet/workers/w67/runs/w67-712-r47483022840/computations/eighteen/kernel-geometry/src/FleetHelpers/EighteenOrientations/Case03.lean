prelude
import FleetHelpers.EighteenOrientations.Model01
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows03 : Word := #[11968, 249857, 249857, 157185, 157185, 142849, 318, 318, 253953, 102662, 102662, 4382, 504, 118790, 3808, 2296, 2296, 11968]
def blocks03 : Word := #[249857, 318, 11968]
def counts03 : Word := #[81, 70, 65, 54, 49, 40, 30, 29, 19, 17, 14, 14, 1, 3, 0, 0, 0, 0]
theorem cert03_dim : dimensions ordinary01 rows03 blocks03 counts03 = true := by decide +kernel
theorem cert03_vertex00 : vertexGeometry rows03 blocks03 0 = true := by decide +kernel
theorem cert03_ordinary00 : ordinaryGeometry ordinary01 rows03 counts03 0 = true := by decide +kernel
theorem cert03_vertex01 : vertexGeometry rows03 blocks03 1 = true := by decide +kernel
theorem cert03_ordinary01 : ordinaryGeometry ordinary01 rows03 counts03 1 = true := by decide +kernel
theorem cert03_vertex02 : vertexGeometry rows03 blocks03 2 = true := by decide +kernel
theorem cert03_ordinary02 : ordinaryGeometry ordinary01 rows03 counts03 2 = true := by decide +kernel
theorem cert03_vertex03 : vertexGeometry rows03 blocks03 3 = true := by decide +kernel
theorem cert03_ordinary03 : ordinaryGeometry ordinary01 rows03 counts03 3 = true := by decide +kernel
theorem cert03_vertex04 : vertexGeometry rows03 blocks03 4 = true := by decide +kernel
theorem cert03_ordinary04 : ordinaryGeometry ordinary01 rows03 counts03 4 = true := by decide +kernel
theorem cert03_vertex05 : vertexGeometry rows03 blocks03 5 = true := by decide +kernel
theorem cert03_ordinary05 : ordinaryGeometry ordinary01 rows03 counts03 5 = true := by decide +kernel
theorem cert03_vertex06 : vertexGeometry rows03 blocks03 6 = true := by decide +kernel
theorem cert03_ordinary06 : ordinaryGeometry ordinary01 rows03 counts03 6 = true := by decide +kernel
theorem cert03_vertex07 : vertexGeometry rows03 blocks03 7 = true := by decide +kernel
theorem cert03_ordinary07 : ordinaryGeometry ordinary01 rows03 counts03 7 = true := by decide +kernel
theorem cert03_vertex08 : vertexGeometry rows03 blocks03 8 = true := by decide +kernel
theorem cert03_ordinary08 : ordinaryGeometry ordinary01 rows03 counts03 8 = true := by decide +kernel
theorem cert03_vertex09 : vertexGeometry rows03 blocks03 9 = true := by decide +kernel
theorem cert03_ordinary09 : ordinaryGeometry ordinary01 rows03 counts03 9 = true := by decide +kernel
theorem cert03_vertex10 : vertexGeometry rows03 blocks03 10 = true := by decide +kernel
theorem cert03_ordinary10 : ordinaryGeometry ordinary01 rows03 counts03 10 = true := by decide +kernel
theorem cert03_vertex11 : vertexGeometry rows03 blocks03 11 = true := by decide +kernel
theorem cert03_ordinary11 : ordinaryGeometry ordinary01 rows03 counts03 11 = true := by decide +kernel
theorem cert03_vertex12 : vertexGeometry rows03 blocks03 12 = true := by decide +kernel
theorem cert03_ordinary12 : ordinaryGeometry ordinary01 rows03 counts03 12 = true := by decide +kernel
theorem cert03_vertex13 : vertexGeometry rows03 blocks03 13 = true := by decide +kernel
theorem cert03_ordinary13 : ordinaryGeometry ordinary01 rows03 counts03 13 = true := by decide +kernel
theorem cert03_vertex14 : vertexGeometry rows03 blocks03 14 = true := by decide +kernel
theorem cert03_ordinary14 : ordinaryGeometry ordinary01 rows03 counts03 14 = true := by decide +kernel
theorem cert03_vertex15 : vertexGeometry rows03 blocks03 15 = true := by decide +kernel
theorem cert03_ordinary15 : ordinaryGeometry ordinary01 rows03 counts03 15 = true := by decide +kernel
theorem cert03_vertex16 : vertexGeometry rows03 blocks03 16 = true := by decide +kernel
theorem cert03_ordinary16 : ordinaryGeometry ordinary01 rows03 counts03 16 = true := by decide +kernel
theorem cert03_vertex17 : vertexGeometry rows03 blocks03 17 = true := by decide +kernel
theorem cert03_ordinary17 : ordinaryGeometry ordinary01 rows03 counts03 17 = true := by decide +kernel

def verified03 : Prop :=
    dimensions ordinary01 rows03 blocks03 counts03 = true ∧
    vertexGeometry rows03 blocks03 0 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 0 = true ∧
    vertexGeometry rows03 blocks03 1 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 1 = true ∧
    vertexGeometry rows03 blocks03 2 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 2 = true ∧
    vertexGeometry rows03 blocks03 3 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 3 = true ∧
    vertexGeometry rows03 blocks03 4 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 4 = true ∧
    vertexGeometry rows03 blocks03 5 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 5 = true ∧
    vertexGeometry rows03 blocks03 6 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 6 = true ∧
    vertexGeometry rows03 blocks03 7 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 7 = true ∧
    vertexGeometry rows03 blocks03 8 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 8 = true ∧
    vertexGeometry rows03 blocks03 9 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 9 = true ∧
    vertexGeometry rows03 blocks03 10 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 10 = true ∧
    vertexGeometry rows03 blocks03 11 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 11 = true ∧
    vertexGeometry rows03 blocks03 12 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 12 = true ∧
    vertexGeometry rows03 blocks03 13 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 13 = true ∧
    vertexGeometry rows03 blocks03 14 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 14 = true ∧
    vertexGeometry rows03 blocks03 15 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 15 = true ∧
    vertexGeometry rows03 blocks03 16 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 16 = true ∧
    vertexGeometry rows03 blocks03 17 = true ∧
    ordinaryGeometry ordinary01 rows03 counts03 17 = true
theorem valid03 : verified03 :=
  ⟨cert03_dim, cert03_vertex00, cert03_ordinary00, cert03_vertex01, cert03_ordinary01, cert03_vertex02, cert03_ordinary02, cert03_vertex03, cert03_ordinary03, cert03_vertex04, cert03_ordinary04, cert03_vertex05, cert03_ordinary05, cert03_vertex06, cert03_ordinary06, cert03_vertex07, cert03_ordinary07, cert03_vertex08, cert03_ordinary08, cert03_vertex09, cert03_ordinary09, cert03_vertex10, cert03_ordinary10, cert03_vertex11, cert03_ordinary11, cert03_vertex12, cert03_ordinary12, cert03_vertex13, cert03_ordinary13, cert03_vertex14, cert03_ordinary14, cert03_vertex15, cert03_ordinary15, cert03_vertex16, cert03_ordinary16, cert03_vertex17, cert03_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid03
