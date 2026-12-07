prelude
import FleetHelpers.EighteenOrientations.Model09
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows19 : Word := #[98784, 98784, 98784, 229383, 229383, 7704, 7704, 7704, 7704, 155655, 155655, 155655, 155655, 504, 504, 32256, 32256, 98784]
def blocks19 : Word := #[155655, 7704, 98784]
def counts19 : Word := #[81, 75, 69, 48, 45, 39, 35, 31, 27, 12, 9, 6, 3, 3, 3, 0, 0, 0]
theorem cert19_dim : dimensions ordinary09 rows19 blocks19 counts19 = true := by decide +kernel
theorem cert19_vertex00 : vertexGeometry rows19 blocks19 0 = true := by decide +kernel
theorem cert19_ordinary00 : ordinaryGeometry ordinary09 rows19 counts19 0 = true := by decide +kernel
theorem cert19_vertex01 : vertexGeometry rows19 blocks19 1 = true := by decide +kernel
theorem cert19_ordinary01 : ordinaryGeometry ordinary09 rows19 counts19 1 = true := by decide +kernel
theorem cert19_vertex02 : vertexGeometry rows19 blocks19 2 = true := by decide +kernel
theorem cert19_ordinary02 : ordinaryGeometry ordinary09 rows19 counts19 2 = true := by decide +kernel
theorem cert19_vertex03 : vertexGeometry rows19 blocks19 3 = true := by decide +kernel
theorem cert19_ordinary03 : ordinaryGeometry ordinary09 rows19 counts19 3 = true := by decide +kernel
theorem cert19_vertex04 : vertexGeometry rows19 blocks19 4 = true := by decide +kernel
theorem cert19_ordinary04 : ordinaryGeometry ordinary09 rows19 counts19 4 = true := by decide +kernel
theorem cert19_vertex05 : vertexGeometry rows19 blocks19 5 = true := by decide +kernel
theorem cert19_ordinary05 : ordinaryGeometry ordinary09 rows19 counts19 5 = true := by decide +kernel
theorem cert19_vertex06 : vertexGeometry rows19 blocks19 6 = true := by decide +kernel
theorem cert19_ordinary06 : ordinaryGeometry ordinary09 rows19 counts19 6 = true := by decide +kernel
theorem cert19_vertex07 : vertexGeometry rows19 blocks19 7 = true := by decide +kernel
theorem cert19_ordinary07 : ordinaryGeometry ordinary09 rows19 counts19 7 = true := by decide +kernel
theorem cert19_vertex08 : vertexGeometry rows19 blocks19 8 = true := by decide +kernel
theorem cert19_ordinary08 : ordinaryGeometry ordinary09 rows19 counts19 8 = true := by decide +kernel
theorem cert19_vertex09 : vertexGeometry rows19 blocks19 9 = true := by decide +kernel
theorem cert19_ordinary09 : ordinaryGeometry ordinary09 rows19 counts19 9 = true := by decide +kernel
theorem cert19_vertex10 : vertexGeometry rows19 blocks19 10 = true := by decide +kernel
theorem cert19_ordinary10 : ordinaryGeometry ordinary09 rows19 counts19 10 = true := by decide +kernel
theorem cert19_vertex11 : vertexGeometry rows19 blocks19 11 = true := by decide +kernel
theorem cert19_ordinary11 : ordinaryGeometry ordinary09 rows19 counts19 11 = true := by decide +kernel
theorem cert19_vertex12 : vertexGeometry rows19 blocks19 12 = true := by decide +kernel
theorem cert19_ordinary12 : ordinaryGeometry ordinary09 rows19 counts19 12 = true := by decide +kernel
theorem cert19_vertex13 : vertexGeometry rows19 blocks19 13 = true := by decide +kernel
theorem cert19_ordinary13 : ordinaryGeometry ordinary09 rows19 counts19 13 = true := by decide +kernel
theorem cert19_vertex14 : vertexGeometry rows19 blocks19 14 = true := by decide +kernel
theorem cert19_ordinary14 : ordinaryGeometry ordinary09 rows19 counts19 14 = true := by decide +kernel
theorem cert19_vertex15 : vertexGeometry rows19 blocks19 15 = true := by decide +kernel
theorem cert19_ordinary15 : ordinaryGeometry ordinary09 rows19 counts19 15 = true := by decide +kernel
theorem cert19_vertex16 : vertexGeometry rows19 blocks19 16 = true := by decide +kernel
theorem cert19_ordinary16 : ordinaryGeometry ordinary09 rows19 counts19 16 = true := by decide +kernel
theorem cert19_vertex17 : vertexGeometry rows19 blocks19 17 = true := by decide +kernel
theorem cert19_ordinary17 : ordinaryGeometry ordinary09 rows19 counts19 17 = true := by decide +kernel

def verified19 : Prop :=
    dimensions ordinary09 rows19 blocks19 counts19 = true ∧
    vertexGeometry rows19 blocks19 0 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 0 = true ∧
    vertexGeometry rows19 blocks19 1 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 1 = true ∧
    vertexGeometry rows19 blocks19 2 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 2 = true ∧
    vertexGeometry rows19 blocks19 3 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 3 = true ∧
    vertexGeometry rows19 blocks19 4 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 4 = true ∧
    vertexGeometry rows19 blocks19 5 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 5 = true ∧
    vertexGeometry rows19 blocks19 6 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 6 = true ∧
    vertexGeometry rows19 blocks19 7 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 7 = true ∧
    vertexGeometry rows19 blocks19 8 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 8 = true ∧
    vertexGeometry rows19 blocks19 9 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 9 = true ∧
    vertexGeometry rows19 blocks19 10 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 10 = true ∧
    vertexGeometry rows19 blocks19 11 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 11 = true ∧
    vertexGeometry rows19 blocks19 12 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 12 = true ∧
    vertexGeometry rows19 blocks19 13 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 13 = true ∧
    vertexGeometry rows19 blocks19 14 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 14 = true ∧
    vertexGeometry rows19 blocks19 15 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 15 = true ∧
    vertexGeometry rows19 blocks19 16 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 16 = true ∧
    vertexGeometry rows19 blocks19 17 = true ∧
    ordinaryGeometry ordinary09 rows19 counts19 17 = true
theorem valid19 : verified19 :=
  ⟨cert19_dim, cert19_vertex00, cert19_ordinary00, cert19_vertex01, cert19_ordinary01, cert19_vertex02, cert19_ordinary02, cert19_vertex03, cert19_ordinary03, cert19_vertex04, cert19_ordinary04, cert19_vertex05, cert19_ordinary05, cert19_vertex06, cert19_ordinary06, cert19_vertex07, cert19_ordinary07, cert19_vertex08, cert19_ordinary08, cert19_vertex09, cert19_ordinary09, cert19_vertex10, cert19_ordinary10, cert19_vertex11, cert19_ordinary11, cert19_vertex12, cert19_ordinary12, cert19_vertex13, cert19_ordinary13, cert19_vertex14, cert19_ordinary14, cert19_vertex15, cert19_ordinary15, cert19_vertex16, cert19_ordinary16, cert19_vertex17, cert19_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid19
