prelude
import FleetHelpers.EighteenOrientations.Model01
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows02 : Word := #[11968, 444, 249857, 157185, 157185, 142849, 318, 142912, 253953, 102662, 102662, 4382, 504, 118790, 3808, 2296, 2296, 118787]
def blocks02 : Word := #[118787, 444, 142912]
def counts02 : Word := #[81, 70, 65, 54, 49, 40, 30, 29, 19, 17, 14, 14, 1, 3, 0, 0, 0, 0]
theorem cert02_dim : dimensions ordinary01 rows02 blocks02 counts02 = true := by decide +kernel
theorem cert02_vertex00 : vertexGeometry rows02 blocks02 0 = true := by decide +kernel
theorem cert02_ordinary00 : ordinaryGeometry ordinary01 rows02 counts02 0 = true := by decide +kernel
theorem cert02_vertex01 : vertexGeometry rows02 blocks02 1 = true := by decide +kernel
theorem cert02_ordinary01 : ordinaryGeometry ordinary01 rows02 counts02 1 = true := by decide +kernel
theorem cert02_vertex02 : vertexGeometry rows02 blocks02 2 = true := by decide +kernel
theorem cert02_ordinary02 : ordinaryGeometry ordinary01 rows02 counts02 2 = true := by decide +kernel
theorem cert02_vertex03 : vertexGeometry rows02 blocks02 3 = true := by decide +kernel
theorem cert02_ordinary03 : ordinaryGeometry ordinary01 rows02 counts02 3 = true := by decide +kernel
theorem cert02_vertex04 : vertexGeometry rows02 blocks02 4 = true := by decide +kernel
theorem cert02_ordinary04 : ordinaryGeometry ordinary01 rows02 counts02 4 = true := by decide +kernel
theorem cert02_vertex05 : vertexGeometry rows02 blocks02 5 = true := by decide +kernel
theorem cert02_ordinary05 : ordinaryGeometry ordinary01 rows02 counts02 5 = true := by decide +kernel
theorem cert02_vertex06 : vertexGeometry rows02 blocks02 6 = true := by decide +kernel
theorem cert02_ordinary06 : ordinaryGeometry ordinary01 rows02 counts02 6 = true := by decide +kernel
theorem cert02_vertex07 : vertexGeometry rows02 blocks02 7 = true := by decide +kernel
theorem cert02_ordinary07 : ordinaryGeometry ordinary01 rows02 counts02 7 = true := by decide +kernel
theorem cert02_vertex08 : vertexGeometry rows02 blocks02 8 = true := by decide +kernel
theorem cert02_ordinary08 : ordinaryGeometry ordinary01 rows02 counts02 8 = true := by decide +kernel
theorem cert02_vertex09 : vertexGeometry rows02 blocks02 9 = true := by decide +kernel
theorem cert02_ordinary09 : ordinaryGeometry ordinary01 rows02 counts02 9 = true := by decide +kernel
theorem cert02_vertex10 : vertexGeometry rows02 blocks02 10 = true := by decide +kernel
theorem cert02_ordinary10 : ordinaryGeometry ordinary01 rows02 counts02 10 = true := by decide +kernel
theorem cert02_vertex11 : vertexGeometry rows02 blocks02 11 = true := by decide +kernel
theorem cert02_ordinary11 : ordinaryGeometry ordinary01 rows02 counts02 11 = true := by decide +kernel
theorem cert02_vertex12 : vertexGeometry rows02 blocks02 12 = true := by decide +kernel
theorem cert02_ordinary12 : ordinaryGeometry ordinary01 rows02 counts02 12 = true := by decide +kernel
theorem cert02_vertex13 : vertexGeometry rows02 blocks02 13 = true := by decide +kernel
theorem cert02_ordinary13 : ordinaryGeometry ordinary01 rows02 counts02 13 = true := by decide +kernel
theorem cert02_vertex14 : vertexGeometry rows02 blocks02 14 = true := by decide +kernel
theorem cert02_ordinary14 : ordinaryGeometry ordinary01 rows02 counts02 14 = true := by decide +kernel
theorem cert02_vertex15 : vertexGeometry rows02 blocks02 15 = true := by decide +kernel
theorem cert02_ordinary15 : ordinaryGeometry ordinary01 rows02 counts02 15 = true := by decide +kernel
theorem cert02_vertex16 : vertexGeometry rows02 blocks02 16 = true := by decide +kernel
theorem cert02_ordinary16 : ordinaryGeometry ordinary01 rows02 counts02 16 = true := by decide +kernel
theorem cert02_vertex17 : vertexGeometry rows02 blocks02 17 = true := by decide +kernel
theorem cert02_ordinary17 : ordinaryGeometry ordinary01 rows02 counts02 17 = true := by decide +kernel

def verified02 : Prop :=
    dimensions ordinary01 rows02 blocks02 counts02 = true ∧
    vertexGeometry rows02 blocks02 0 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 0 = true ∧
    vertexGeometry rows02 blocks02 1 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 1 = true ∧
    vertexGeometry rows02 blocks02 2 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 2 = true ∧
    vertexGeometry rows02 blocks02 3 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 3 = true ∧
    vertexGeometry rows02 blocks02 4 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 4 = true ∧
    vertexGeometry rows02 blocks02 5 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 5 = true ∧
    vertexGeometry rows02 blocks02 6 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 6 = true ∧
    vertexGeometry rows02 blocks02 7 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 7 = true ∧
    vertexGeometry rows02 blocks02 8 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 8 = true ∧
    vertexGeometry rows02 blocks02 9 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 9 = true ∧
    vertexGeometry rows02 blocks02 10 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 10 = true ∧
    vertexGeometry rows02 blocks02 11 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 11 = true ∧
    vertexGeometry rows02 blocks02 12 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 12 = true ∧
    vertexGeometry rows02 blocks02 13 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 13 = true ∧
    vertexGeometry rows02 blocks02 14 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 14 = true ∧
    vertexGeometry rows02 blocks02 15 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 15 = true ∧
    vertexGeometry rows02 blocks02 16 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 16 = true ∧
    vertexGeometry rows02 blocks02 17 = true ∧
    ordinaryGeometry ordinary01 rows02 counts02 17 = true
theorem valid02 : verified02 :=
  ⟨cert02_dim, cert02_vertex00, cert02_ordinary00, cert02_vertex01, cert02_ordinary01, cert02_vertex02, cert02_ordinary02, cert02_vertex03, cert02_ordinary03, cert02_vertex04, cert02_ordinary04, cert02_vertex05, cert02_ordinary05, cert02_vertex06, cert02_ordinary06, cert02_vertex07, cert02_ordinary07, cert02_vertex08, cert02_ordinary08, cert02_vertex09, cert02_ordinary09, cert02_vertex10, cert02_ordinary10, cert02_vertex11, cert02_ordinary11, cert02_vertex12, cert02_ordinary12, cert02_vertex13, cert02_ordinary13, cert02_vertex14, cert02_ordinary14, cert02_vertex15, cert02_ordinary15, cert02_vertex16, cert02_ordinary16, cert02_vertex17, cert02_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid02
