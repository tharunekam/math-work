prelude
import FleetHelpers.EighteenOrientations.Model15
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows31 : Word := #[252, 252, 116480, 116480, 116480, 14364, 14364, 14364, 145411, 145411, 145411, 245763, 245763, 245763, 2016, 2016, 2016, 252]
def blocks31 : Word := #[245763, 14364, 2016]
def counts31 : Word := #[81, 75, 60, 54, 48, 36, 33, 30, 23, 19, 15, 8, 4, 0, 0, 0, 0, 0]
theorem cert31_dim : dimensions ordinary15 rows31 blocks31 counts31 = true := by decide +kernel
theorem cert31_vertex00 : vertexGeometry rows31 blocks31 0 = true := by decide +kernel
theorem cert31_ordinary00 : ordinaryGeometry ordinary15 rows31 counts31 0 = true := by decide +kernel
theorem cert31_vertex01 : vertexGeometry rows31 blocks31 1 = true := by decide +kernel
theorem cert31_ordinary01 : ordinaryGeometry ordinary15 rows31 counts31 1 = true := by decide +kernel
theorem cert31_vertex02 : vertexGeometry rows31 blocks31 2 = true := by decide +kernel
theorem cert31_ordinary02 : ordinaryGeometry ordinary15 rows31 counts31 2 = true := by decide +kernel
theorem cert31_vertex03 : vertexGeometry rows31 blocks31 3 = true := by decide +kernel
theorem cert31_ordinary03 : ordinaryGeometry ordinary15 rows31 counts31 3 = true := by decide +kernel
theorem cert31_vertex04 : vertexGeometry rows31 blocks31 4 = true := by decide +kernel
theorem cert31_ordinary04 : ordinaryGeometry ordinary15 rows31 counts31 4 = true := by decide +kernel
theorem cert31_vertex05 : vertexGeometry rows31 blocks31 5 = true := by decide +kernel
theorem cert31_ordinary05 : ordinaryGeometry ordinary15 rows31 counts31 5 = true := by decide +kernel
theorem cert31_vertex06 : vertexGeometry rows31 blocks31 6 = true := by decide +kernel
theorem cert31_ordinary06 : ordinaryGeometry ordinary15 rows31 counts31 6 = true := by decide +kernel
theorem cert31_vertex07 : vertexGeometry rows31 blocks31 7 = true := by decide +kernel
theorem cert31_ordinary07 : ordinaryGeometry ordinary15 rows31 counts31 7 = true := by decide +kernel
theorem cert31_vertex08 : vertexGeometry rows31 blocks31 8 = true := by decide +kernel
theorem cert31_ordinary08 : ordinaryGeometry ordinary15 rows31 counts31 8 = true := by decide +kernel
theorem cert31_vertex09 : vertexGeometry rows31 blocks31 9 = true := by decide +kernel
theorem cert31_ordinary09 : ordinaryGeometry ordinary15 rows31 counts31 9 = true := by decide +kernel
theorem cert31_vertex10 : vertexGeometry rows31 blocks31 10 = true := by decide +kernel
theorem cert31_ordinary10 : ordinaryGeometry ordinary15 rows31 counts31 10 = true := by decide +kernel
theorem cert31_vertex11 : vertexGeometry rows31 blocks31 11 = true := by decide +kernel
theorem cert31_ordinary11 : ordinaryGeometry ordinary15 rows31 counts31 11 = true := by decide +kernel
theorem cert31_vertex12 : vertexGeometry rows31 blocks31 12 = true := by decide +kernel
theorem cert31_ordinary12 : ordinaryGeometry ordinary15 rows31 counts31 12 = true := by decide +kernel
theorem cert31_vertex13 : vertexGeometry rows31 blocks31 13 = true := by decide +kernel
theorem cert31_ordinary13 : ordinaryGeometry ordinary15 rows31 counts31 13 = true := by decide +kernel
theorem cert31_vertex14 : vertexGeometry rows31 blocks31 14 = true := by decide +kernel
theorem cert31_ordinary14 : ordinaryGeometry ordinary15 rows31 counts31 14 = true := by decide +kernel
theorem cert31_vertex15 : vertexGeometry rows31 blocks31 15 = true := by decide +kernel
theorem cert31_ordinary15 : ordinaryGeometry ordinary15 rows31 counts31 15 = true := by decide +kernel
theorem cert31_vertex16 : vertexGeometry rows31 blocks31 16 = true := by decide +kernel
theorem cert31_ordinary16 : ordinaryGeometry ordinary15 rows31 counts31 16 = true := by decide +kernel
theorem cert31_vertex17 : vertexGeometry rows31 blocks31 17 = true := by decide +kernel
theorem cert31_ordinary17 : ordinaryGeometry ordinary15 rows31 counts31 17 = true := by decide +kernel

def verified31 : Prop :=
    dimensions ordinary15 rows31 blocks31 counts31 = true ∧
    vertexGeometry rows31 blocks31 0 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 0 = true ∧
    vertexGeometry rows31 blocks31 1 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 1 = true ∧
    vertexGeometry rows31 blocks31 2 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 2 = true ∧
    vertexGeometry rows31 blocks31 3 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 3 = true ∧
    vertexGeometry rows31 blocks31 4 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 4 = true ∧
    vertexGeometry rows31 blocks31 5 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 5 = true ∧
    vertexGeometry rows31 blocks31 6 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 6 = true ∧
    vertexGeometry rows31 blocks31 7 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 7 = true ∧
    vertexGeometry rows31 blocks31 8 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 8 = true ∧
    vertexGeometry rows31 blocks31 9 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 9 = true ∧
    vertexGeometry rows31 blocks31 10 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 10 = true ∧
    vertexGeometry rows31 blocks31 11 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 11 = true ∧
    vertexGeometry rows31 blocks31 12 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 12 = true ∧
    vertexGeometry rows31 blocks31 13 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 13 = true ∧
    vertexGeometry rows31 blocks31 14 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 14 = true ∧
    vertexGeometry rows31 blocks31 15 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 15 = true ∧
    vertexGeometry rows31 blocks31 16 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 16 = true ∧
    vertexGeometry rows31 blocks31 17 = true ∧
    ordinaryGeometry ordinary15 rows31 counts31 17 = true
theorem valid31 : verified31 :=
  ⟨cert31_dim, cert31_vertex00, cert31_ordinary00, cert31_vertex01, cert31_ordinary01, cert31_vertex02, cert31_ordinary02, cert31_vertex03, cert31_ordinary03, cert31_vertex04, cert31_ordinary04, cert31_vertex05, cert31_ordinary05, cert31_vertex06, cert31_ordinary06, cert31_vertex07, cert31_ordinary07, cert31_vertex08, cert31_ordinary08, cert31_vertex09, cert31_ordinary09, cert31_vertex10, cert31_ordinary10, cert31_vertex11, cert31_ordinary11, cert31_vertex12, cert31_ordinary12, cert31_vertex13, cert31_ordinary13, cert31_vertex14, cert31_ordinary14, cert31_vertex15, cert31_ordinary15, cert31_vertex16, cert31_ordinary16, cert31_vertex17, cert31_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid31
