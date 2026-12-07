prelude
import FleetHelpers.EighteenOrientations.Model05
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows10 : Word := #[1340, 181761, 71874, 71874, 6594, 17948, 188929, 188929, 50700, 210945, 80064, 4578, 253953, 318, 239617, 1596, 498, 1340]
def blocks10 : Word := #[239617, 4578, 17948]
def counts10 : Word := #[81, 70, 61, 56, 50, 45, 32, 27, 28, 16, 15, 5, 0, 0, 0, 0, 0, 0]
theorem cert10_dim : dimensions ordinary05 rows10 blocks10 counts10 = true := by decide +kernel
theorem cert10_vertex00 : vertexGeometry rows10 blocks10 0 = true := by decide +kernel
theorem cert10_ordinary00 : ordinaryGeometry ordinary05 rows10 counts10 0 = true := by decide +kernel
theorem cert10_vertex01 : vertexGeometry rows10 blocks10 1 = true := by decide +kernel
theorem cert10_ordinary01 : ordinaryGeometry ordinary05 rows10 counts10 1 = true := by decide +kernel
theorem cert10_vertex02 : vertexGeometry rows10 blocks10 2 = true := by decide +kernel
theorem cert10_ordinary02 : ordinaryGeometry ordinary05 rows10 counts10 2 = true := by decide +kernel
theorem cert10_vertex03 : vertexGeometry rows10 blocks10 3 = true := by decide +kernel
theorem cert10_ordinary03 : ordinaryGeometry ordinary05 rows10 counts10 3 = true := by decide +kernel
theorem cert10_vertex04 : vertexGeometry rows10 blocks10 4 = true := by decide +kernel
theorem cert10_ordinary04 : ordinaryGeometry ordinary05 rows10 counts10 4 = true := by decide +kernel
theorem cert10_vertex05 : vertexGeometry rows10 blocks10 5 = true := by decide +kernel
theorem cert10_ordinary05 : ordinaryGeometry ordinary05 rows10 counts10 5 = true := by decide +kernel
theorem cert10_vertex06 : vertexGeometry rows10 blocks10 6 = true := by decide +kernel
theorem cert10_ordinary06 : ordinaryGeometry ordinary05 rows10 counts10 6 = true := by decide +kernel
theorem cert10_vertex07 : vertexGeometry rows10 blocks10 7 = true := by decide +kernel
theorem cert10_ordinary07 : ordinaryGeometry ordinary05 rows10 counts10 7 = true := by decide +kernel
theorem cert10_vertex08 : vertexGeometry rows10 blocks10 8 = true := by decide +kernel
theorem cert10_ordinary08 : ordinaryGeometry ordinary05 rows10 counts10 8 = true := by decide +kernel
theorem cert10_vertex09 : vertexGeometry rows10 blocks10 9 = true := by decide +kernel
theorem cert10_ordinary09 : ordinaryGeometry ordinary05 rows10 counts10 9 = true := by decide +kernel
theorem cert10_vertex10 : vertexGeometry rows10 blocks10 10 = true := by decide +kernel
theorem cert10_ordinary10 : ordinaryGeometry ordinary05 rows10 counts10 10 = true := by decide +kernel
theorem cert10_vertex11 : vertexGeometry rows10 blocks10 11 = true := by decide +kernel
theorem cert10_ordinary11 : ordinaryGeometry ordinary05 rows10 counts10 11 = true := by decide +kernel
theorem cert10_vertex12 : vertexGeometry rows10 blocks10 12 = true := by decide +kernel
theorem cert10_ordinary12 : ordinaryGeometry ordinary05 rows10 counts10 12 = true := by decide +kernel
theorem cert10_vertex13 : vertexGeometry rows10 blocks10 13 = true := by decide +kernel
theorem cert10_ordinary13 : ordinaryGeometry ordinary05 rows10 counts10 13 = true := by decide +kernel
theorem cert10_vertex14 : vertexGeometry rows10 blocks10 14 = true := by decide +kernel
theorem cert10_ordinary14 : ordinaryGeometry ordinary05 rows10 counts10 14 = true := by decide +kernel
theorem cert10_vertex15 : vertexGeometry rows10 blocks10 15 = true := by decide +kernel
theorem cert10_ordinary15 : ordinaryGeometry ordinary05 rows10 counts10 15 = true := by decide +kernel
theorem cert10_vertex16 : vertexGeometry rows10 blocks10 16 = true := by decide +kernel
theorem cert10_ordinary16 : ordinaryGeometry ordinary05 rows10 counts10 16 = true := by decide +kernel
theorem cert10_vertex17 : vertexGeometry rows10 blocks10 17 = true := by decide +kernel
theorem cert10_ordinary17 : ordinaryGeometry ordinary05 rows10 counts10 17 = true := by decide +kernel

def verified10 : Prop :=
    dimensions ordinary05 rows10 blocks10 counts10 = true ∧
    vertexGeometry rows10 blocks10 0 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 0 = true ∧
    vertexGeometry rows10 blocks10 1 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 1 = true ∧
    vertexGeometry rows10 blocks10 2 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 2 = true ∧
    vertexGeometry rows10 blocks10 3 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 3 = true ∧
    vertexGeometry rows10 blocks10 4 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 4 = true ∧
    vertexGeometry rows10 blocks10 5 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 5 = true ∧
    vertexGeometry rows10 blocks10 6 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 6 = true ∧
    vertexGeometry rows10 blocks10 7 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 7 = true ∧
    vertexGeometry rows10 blocks10 8 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 8 = true ∧
    vertexGeometry rows10 blocks10 9 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 9 = true ∧
    vertexGeometry rows10 blocks10 10 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 10 = true ∧
    vertexGeometry rows10 blocks10 11 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 11 = true ∧
    vertexGeometry rows10 blocks10 12 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 12 = true ∧
    vertexGeometry rows10 blocks10 13 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 13 = true ∧
    vertexGeometry rows10 blocks10 14 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 14 = true ∧
    vertexGeometry rows10 blocks10 15 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 15 = true ∧
    vertexGeometry rows10 blocks10 16 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 16 = true ∧
    vertexGeometry rows10 blocks10 17 = true ∧
    ordinaryGeometry ordinary05 rows10 counts10 17 = true
theorem valid10 : verified10 :=
  ⟨cert10_dim, cert10_vertex00, cert10_ordinary00, cert10_vertex01, cert10_ordinary01, cert10_vertex02, cert10_ordinary02, cert10_vertex03, cert10_ordinary03, cert10_vertex04, cert10_ordinary04, cert10_vertex05, cert10_ordinary05, cert10_vertex06, cert10_ordinary06, cert10_vertex07, cert10_ordinary07, cert10_vertex08, cert10_ordinary08, cert10_vertex09, cert10_ordinary09, cert10_vertex10, cert10_ordinary10, cert10_vertex11, cert10_ordinary11, cert10_vertex12, cert10_ordinary12, cert10_vertex13, cert10_ordinary13, cert10_vertex14, cert10_ordinary14, cert10_vertex15, cert10_ordinary15, cert10_vertex16, cert10_ordinary16, cert10_vertex17, cert10_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid10
