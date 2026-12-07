prelude
import FleetHelpers.EighteenOrientations.Model12
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows24 : Word := #[6264, 6264, 6264, 26496, 26496, 26496, 26496, 229383, 229383, 229383, 229383, 14208, 98424, 180231, 8064, 67704, 155655, 6264]
def blocks24 : Word := #[180231, 67704, 14208]
def counts24 : Word := #[81, 75, 69, 51, 45, 39, 33, 22, 19, 16, 13, 11, 9, 1, 1, 1, 0, 0]
theorem cert24_dim : dimensions ordinary12 rows24 blocks24 counts24 = true := by decide +kernel
theorem cert24_vertex00 : vertexGeometry rows24 blocks24 0 = true := by decide +kernel
theorem cert24_ordinary00 : ordinaryGeometry ordinary12 rows24 counts24 0 = true := by decide +kernel
theorem cert24_vertex01 : vertexGeometry rows24 blocks24 1 = true := by decide +kernel
theorem cert24_ordinary01 : ordinaryGeometry ordinary12 rows24 counts24 1 = true := by decide +kernel
theorem cert24_vertex02 : vertexGeometry rows24 blocks24 2 = true := by decide +kernel
theorem cert24_ordinary02 : ordinaryGeometry ordinary12 rows24 counts24 2 = true := by decide +kernel
theorem cert24_vertex03 : vertexGeometry rows24 blocks24 3 = true := by decide +kernel
theorem cert24_ordinary03 : ordinaryGeometry ordinary12 rows24 counts24 3 = true := by decide +kernel
theorem cert24_vertex04 : vertexGeometry rows24 blocks24 4 = true := by decide +kernel
theorem cert24_ordinary04 : ordinaryGeometry ordinary12 rows24 counts24 4 = true := by decide +kernel
theorem cert24_vertex05 : vertexGeometry rows24 blocks24 5 = true := by decide +kernel
theorem cert24_ordinary05 : ordinaryGeometry ordinary12 rows24 counts24 5 = true := by decide +kernel
theorem cert24_vertex06 : vertexGeometry rows24 blocks24 6 = true := by decide +kernel
theorem cert24_ordinary06 : ordinaryGeometry ordinary12 rows24 counts24 6 = true := by decide +kernel
theorem cert24_vertex07 : vertexGeometry rows24 blocks24 7 = true := by decide +kernel
theorem cert24_ordinary07 : ordinaryGeometry ordinary12 rows24 counts24 7 = true := by decide +kernel
theorem cert24_vertex08 : vertexGeometry rows24 blocks24 8 = true := by decide +kernel
theorem cert24_ordinary08 : ordinaryGeometry ordinary12 rows24 counts24 8 = true := by decide +kernel
theorem cert24_vertex09 : vertexGeometry rows24 blocks24 9 = true := by decide +kernel
theorem cert24_ordinary09 : ordinaryGeometry ordinary12 rows24 counts24 9 = true := by decide +kernel
theorem cert24_vertex10 : vertexGeometry rows24 blocks24 10 = true := by decide +kernel
theorem cert24_ordinary10 : ordinaryGeometry ordinary12 rows24 counts24 10 = true := by decide +kernel
theorem cert24_vertex11 : vertexGeometry rows24 blocks24 11 = true := by decide +kernel
theorem cert24_ordinary11 : ordinaryGeometry ordinary12 rows24 counts24 11 = true := by decide +kernel
theorem cert24_vertex12 : vertexGeometry rows24 blocks24 12 = true := by decide +kernel
theorem cert24_ordinary12 : ordinaryGeometry ordinary12 rows24 counts24 12 = true := by decide +kernel
theorem cert24_vertex13 : vertexGeometry rows24 blocks24 13 = true := by decide +kernel
theorem cert24_ordinary13 : ordinaryGeometry ordinary12 rows24 counts24 13 = true := by decide +kernel
theorem cert24_vertex14 : vertexGeometry rows24 blocks24 14 = true := by decide +kernel
theorem cert24_ordinary14 : ordinaryGeometry ordinary12 rows24 counts24 14 = true := by decide +kernel
theorem cert24_vertex15 : vertexGeometry rows24 blocks24 15 = true := by decide +kernel
theorem cert24_ordinary15 : ordinaryGeometry ordinary12 rows24 counts24 15 = true := by decide +kernel
theorem cert24_vertex16 : vertexGeometry rows24 blocks24 16 = true := by decide +kernel
theorem cert24_ordinary16 : ordinaryGeometry ordinary12 rows24 counts24 16 = true := by decide +kernel
theorem cert24_vertex17 : vertexGeometry rows24 blocks24 17 = true := by decide +kernel
theorem cert24_ordinary17 : ordinaryGeometry ordinary12 rows24 counts24 17 = true := by decide +kernel

def verified24 : Prop :=
    dimensions ordinary12 rows24 blocks24 counts24 = true ∧
    vertexGeometry rows24 blocks24 0 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 0 = true ∧
    vertexGeometry rows24 blocks24 1 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 1 = true ∧
    vertexGeometry rows24 blocks24 2 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 2 = true ∧
    vertexGeometry rows24 blocks24 3 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 3 = true ∧
    vertexGeometry rows24 blocks24 4 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 4 = true ∧
    vertexGeometry rows24 blocks24 5 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 5 = true ∧
    vertexGeometry rows24 blocks24 6 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 6 = true ∧
    vertexGeometry rows24 blocks24 7 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 7 = true ∧
    vertexGeometry rows24 blocks24 8 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 8 = true ∧
    vertexGeometry rows24 blocks24 9 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 9 = true ∧
    vertexGeometry rows24 blocks24 10 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 10 = true ∧
    vertexGeometry rows24 blocks24 11 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 11 = true ∧
    vertexGeometry rows24 blocks24 12 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 12 = true ∧
    vertexGeometry rows24 blocks24 13 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 13 = true ∧
    vertexGeometry rows24 blocks24 14 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 14 = true ∧
    vertexGeometry rows24 blocks24 15 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 15 = true ∧
    vertexGeometry rows24 blocks24 16 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 16 = true ∧
    vertexGeometry rows24 blocks24 17 = true ∧
    ordinaryGeometry ordinary12 rows24 counts24 17 = true
theorem valid24 : verified24 :=
  ⟨cert24_dim, cert24_vertex00, cert24_ordinary00, cert24_vertex01, cert24_ordinary01, cert24_vertex02, cert24_ordinary02, cert24_vertex03, cert24_ordinary03, cert24_vertex04, cert24_ordinary04, cert24_vertex05, cert24_ordinary05, cert24_vertex06, cert24_ordinary06, cert24_vertex07, cert24_ordinary07, cert24_vertex08, cert24_ordinary08, cert24_vertex09, cert24_ordinary09, cert24_vertex10, cert24_ordinary10, cert24_vertex11, cert24_ordinary11, cert24_vertex12, cert24_ordinary12, cert24_vertex13, cert24_ordinary13, cert24_vertex14, cert24_ordinary14, cert24_vertex15, cert24_ordinary15, cert24_vertex16, cert24_ordinary16, cert24_vertex17, cert24_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid24
