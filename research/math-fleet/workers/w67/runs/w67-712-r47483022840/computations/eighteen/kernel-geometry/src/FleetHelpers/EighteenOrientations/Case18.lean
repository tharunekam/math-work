prelude
import FleetHelpers.EighteenOrientations.Model09
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows18 : Word := #[98784, 98784, 98784, 229383, 229383, 7704, 7704, 229728, 7704, 7320, 155655, 155655, 155655, 504, 504, 32256, 32256, 25095]
def blocks18 : Word := #[25095, 7320, 229728]
def counts18 : Word := #[81, 75, 69, 48, 45, 39, 35, 31, 27, 12, 9, 6, 3, 3, 3, 0, 0, 0]
theorem cert18_dim : dimensions ordinary09 rows18 blocks18 counts18 = true := by decide +kernel
theorem cert18_vertex00 : vertexGeometry rows18 blocks18 0 = true := by decide +kernel
theorem cert18_ordinary00 : ordinaryGeometry ordinary09 rows18 counts18 0 = true := by decide +kernel
theorem cert18_vertex01 : vertexGeometry rows18 blocks18 1 = true := by decide +kernel
theorem cert18_ordinary01 : ordinaryGeometry ordinary09 rows18 counts18 1 = true := by decide +kernel
theorem cert18_vertex02 : vertexGeometry rows18 blocks18 2 = true := by decide +kernel
theorem cert18_ordinary02 : ordinaryGeometry ordinary09 rows18 counts18 2 = true := by decide +kernel
theorem cert18_vertex03 : vertexGeometry rows18 blocks18 3 = true := by decide +kernel
theorem cert18_ordinary03 : ordinaryGeometry ordinary09 rows18 counts18 3 = true := by decide +kernel
theorem cert18_vertex04 : vertexGeometry rows18 blocks18 4 = true := by decide +kernel
theorem cert18_ordinary04 : ordinaryGeometry ordinary09 rows18 counts18 4 = true := by decide +kernel
theorem cert18_vertex05 : vertexGeometry rows18 blocks18 5 = true := by decide +kernel
theorem cert18_ordinary05 : ordinaryGeometry ordinary09 rows18 counts18 5 = true := by decide +kernel
theorem cert18_vertex06 : vertexGeometry rows18 blocks18 6 = true := by decide +kernel
theorem cert18_ordinary06 : ordinaryGeometry ordinary09 rows18 counts18 6 = true := by decide +kernel
theorem cert18_vertex07 : vertexGeometry rows18 blocks18 7 = true := by decide +kernel
theorem cert18_ordinary07 : ordinaryGeometry ordinary09 rows18 counts18 7 = true := by decide +kernel
theorem cert18_vertex08 : vertexGeometry rows18 blocks18 8 = true := by decide +kernel
theorem cert18_ordinary08 : ordinaryGeometry ordinary09 rows18 counts18 8 = true := by decide +kernel
theorem cert18_vertex09 : vertexGeometry rows18 blocks18 9 = true := by decide +kernel
theorem cert18_ordinary09 : ordinaryGeometry ordinary09 rows18 counts18 9 = true := by decide +kernel
theorem cert18_vertex10 : vertexGeometry rows18 blocks18 10 = true := by decide +kernel
theorem cert18_ordinary10 : ordinaryGeometry ordinary09 rows18 counts18 10 = true := by decide +kernel
theorem cert18_vertex11 : vertexGeometry rows18 blocks18 11 = true := by decide +kernel
theorem cert18_ordinary11 : ordinaryGeometry ordinary09 rows18 counts18 11 = true := by decide +kernel
theorem cert18_vertex12 : vertexGeometry rows18 blocks18 12 = true := by decide +kernel
theorem cert18_ordinary12 : ordinaryGeometry ordinary09 rows18 counts18 12 = true := by decide +kernel
theorem cert18_vertex13 : vertexGeometry rows18 blocks18 13 = true := by decide +kernel
theorem cert18_ordinary13 : ordinaryGeometry ordinary09 rows18 counts18 13 = true := by decide +kernel
theorem cert18_vertex14 : vertexGeometry rows18 blocks18 14 = true := by decide +kernel
theorem cert18_ordinary14 : ordinaryGeometry ordinary09 rows18 counts18 14 = true := by decide +kernel
theorem cert18_vertex15 : vertexGeometry rows18 blocks18 15 = true := by decide +kernel
theorem cert18_ordinary15 : ordinaryGeometry ordinary09 rows18 counts18 15 = true := by decide +kernel
theorem cert18_vertex16 : vertexGeometry rows18 blocks18 16 = true := by decide +kernel
theorem cert18_ordinary16 : ordinaryGeometry ordinary09 rows18 counts18 16 = true := by decide +kernel
theorem cert18_vertex17 : vertexGeometry rows18 blocks18 17 = true := by decide +kernel
theorem cert18_ordinary17 : ordinaryGeometry ordinary09 rows18 counts18 17 = true := by decide +kernel

def verified18 : Prop :=
    dimensions ordinary09 rows18 blocks18 counts18 = true ∧
    vertexGeometry rows18 blocks18 0 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 0 = true ∧
    vertexGeometry rows18 blocks18 1 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 1 = true ∧
    vertexGeometry rows18 blocks18 2 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 2 = true ∧
    vertexGeometry rows18 blocks18 3 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 3 = true ∧
    vertexGeometry rows18 blocks18 4 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 4 = true ∧
    vertexGeometry rows18 blocks18 5 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 5 = true ∧
    vertexGeometry rows18 blocks18 6 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 6 = true ∧
    vertexGeometry rows18 blocks18 7 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 7 = true ∧
    vertexGeometry rows18 blocks18 8 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 8 = true ∧
    vertexGeometry rows18 blocks18 9 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 9 = true ∧
    vertexGeometry rows18 blocks18 10 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 10 = true ∧
    vertexGeometry rows18 blocks18 11 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 11 = true ∧
    vertexGeometry rows18 blocks18 12 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 12 = true ∧
    vertexGeometry rows18 blocks18 13 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 13 = true ∧
    vertexGeometry rows18 blocks18 14 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 14 = true ∧
    vertexGeometry rows18 blocks18 15 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 15 = true ∧
    vertexGeometry rows18 blocks18 16 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 16 = true ∧
    vertexGeometry rows18 blocks18 17 = true ∧
    ordinaryGeometry ordinary09 rows18 counts18 17 = true
theorem valid18 : verified18 :=
  ⟨cert18_dim, cert18_vertex00, cert18_ordinary00, cert18_vertex01, cert18_ordinary01, cert18_vertex02, cert18_ordinary02, cert18_vertex03, cert18_ordinary03, cert18_vertex04, cert18_ordinary04, cert18_vertex05, cert18_ordinary05, cert18_vertex06, cert18_ordinary06, cert18_vertex07, cert18_ordinary07, cert18_vertex08, cert18_ordinary08, cert18_vertex09, cert18_ordinary09, cert18_vertex10, cert18_ordinary10, cert18_vertex11, cert18_ordinary11, cert18_vertex12, cert18_ordinary12, cert18_vertex13, cert18_ordinary13, cert18_vertex14, cert18_ordinary14, cert18_vertex15, cert18_ordinary15, cert18_vertex16, cert18_ordinary16, cert18_vertex17, cert18_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid18
