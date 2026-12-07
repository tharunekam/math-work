prelude
import FleetHelpers.EighteenOrientations.Model10
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows21 : Word := #[64512, 64512, 64512, 64512, 196623, 196623, 196623, 196623, 196623, 163855, 1008, 1008, 1008, 1008, 1008, 66032, 32256, 64512]
def blocks21 : Word := #[196623, 1008, 64512]
def counts21 : Word := #[81, 75, 69, 63, 37, 35, 33, 31, 29, 22, 2, 2, 2, 2, 2, 1, 0, 0]
theorem cert21_dim : dimensions ordinary10 rows21 blocks21 counts21 = true := by decide +kernel
theorem cert21_vertex00 : vertexGeometry rows21 blocks21 0 = true := by decide +kernel
theorem cert21_ordinary00 : ordinaryGeometry ordinary10 rows21 counts21 0 = true := by decide +kernel
theorem cert21_vertex01 : vertexGeometry rows21 blocks21 1 = true := by decide +kernel
theorem cert21_ordinary01 : ordinaryGeometry ordinary10 rows21 counts21 1 = true := by decide +kernel
theorem cert21_vertex02 : vertexGeometry rows21 blocks21 2 = true := by decide +kernel
theorem cert21_ordinary02 : ordinaryGeometry ordinary10 rows21 counts21 2 = true := by decide +kernel
theorem cert21_vertex03 : vertexGeometry rows21 blocks21 3 = true := by decide +kernel
theorem cert21_ordinary03 : ordinaryGeometry ordinary10 rows21 counts21 3 = true := by decide +kernel
theorem cert21_vertex04 : vertexGeometry rows21 blocks21 4 = true := by decide +kernel
theorem cert21_ordinary04 : ordinaryGeometry ordinary10 rows21 counts21 4 = true := by decide +kernel
theorem cert21_vertex05 : vertexGeometry rows21 blocks21 5 = true := by decide +kernel
theorem cert21_ordinary05 : ordinaryGeometry ordinary10 rows21 counts21 5 = true := by decide +kernel
theorem cert21_vertex06 : vertexGeometry rows21 blocks21 6 = true := by decide +kernel
theorem cert21_ordinary06 : ordinaryGeometry ordinary10 rows21 counts21 6 = true := by decide +kernel
theorem cert21_vertex07 : vertexGeometry rows21 blocks21 7 = true := by decide +kernel
theorem cert21_ordinary07 : ordinaryGeometry ordinary10 rows21 counts21 7 = true := by decide +kernel
theorem cert21_vertex08 : vertexGeometry rows21 blocks21 8 = true := by decide +kernel
theorem cert21_ordinary08 : ordinaryGeometry ordinary10 rows21 counts21 8 = true := by decide +kernel
theorem cert21_vertex09 : vertexGeometry rows21 blocks21 9 = true := by decide +kernel
theorem cert21_ordinary09 : ordinaryGeometry ordinary10 rows21 counts21 9 = true := by decide +kernel
theorem cert21_vertex10 : vertexGeometry rows21 blocks21 10 = true := by decide +kernel
theorem cert21_ordinary10 : ordinaryGeometry ordinary10 rows21 counts21 10 = true := by decide +kernel
theorem cert21_vertex11 : vertexGeometry rows21 blocks21 11 = true := by decide +kernel
theorem cert21_ordinary11 : ordinaryGeometry ordinary10 rows21 counts21 11 = true := by decide +kernel
theorem cert21_vertex12 : vertexGeometry rows21 blocks21 12 = true := by decide +kernel
theorem cert21_ordinary12 : ordinaryGeometry ordinary10 rows21 counts21 12 = true := by decide +kernel
theorem cert21_vertex13 : vertexGeometry rows21 blocks21 13 = true := by decide +kernel
theorem cert21_ordinary13 : ordinaryGeometry ordinary10 rows21 counts21 13 = true := by decide +kernel
theorem cert21_vertex14 : vertexGeometry rows21 blocks21 14 = true := by decide +kernel
theorem cert21_ordinary14 : ordinaryGeometry ordinary10 rows21 counts21 14 = true := by decide +kernel
theorem cert21_vertex15 : vertexGeometry rows21 blocks21 15 = true := by decide +kernel
theorem cert21_ordinary15 : ordinaryGeometry ordinary10 rows21 counts21 15 = true := by decide +kernel
theorem cert21_vertex16 : vertexGeometry rows21 blocks21 16 = true := by decide +kernel
theorem cert21_ordinary16 : ordinaryGeometry ordinary10 rows21 counts21 16 = true := by decide +kernel
theorem cert21_vertex17 : vertexGeometry rows21 blocks21 17 = true := by decide +kernel
theorem cert21_ordinary17 : ordinaryGeometry ordinary10 rows21 counts21 17 = true := by decide +kernel

def verified21 : Prop :=
    dimensions ordinary10 rows21 blocks21 counts21 = true ∧
    vertexGeometry rows21 blocks21 0 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 0 = true ∧
    vertexGeometry rows21 blocks21 1 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 1 = true ∧
    vertexGeometry rows21 blocks21 2 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 2 = true ∧
    vertexGeometry rows21 blocks21 3 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 3 = true ∧
    vertexGeometry rows21 blocks21 4 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 4 = true ∧
    vertexGeometry rows21 blocks21 5 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 5 = true ∧
    vertexGeometry rows21 blocks21 6 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 6 = true ∧
    vertexGeometry rows21 blocks21 7 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 7 = true ∧
    vertexGeometry rows21 blocks21 8 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 8 = true ∧
    vertexGeometry rows21 blocks21 9 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 9 = true ∧
    vertexGeometry rows21 blocks21 10 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 10 = true ∧
    vertexGeometry rows21 blocks21 11 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 11 = true ∧
    vertexGeometry rows21 blocks21 12 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 12 = true ∧
    vertexGeometry rows21 blocks21 13 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 13 = true ∧
    vertexGeometry rows21 blocks21 14 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 14 = true ∧
    vertexGeometry rows21 blocks21 15 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 15 = true ∧
    vertexGeometry rows21 blocks21 16 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 16 = true ∧
    vertexGeometry rows21 blocks21 17 = true ∧
    ordinaryGeometry ordinary10 rows21 counts21 17 = true
theorem valid21 : verified21 :=
  ⟨cert21_dim, cert21_vertex00, cert21_ordinary00, cert21_vertex01, cert21_ordinary01, cert21_vertex02, cert21_ordinary02, cert21_vertex03, cert21_ordinary03, cert21_vertex04, cert21_ordinary04, cert21_vertex05, cert21_ordinary05, cert21_vertex06, cert21_ordinary06, cert21_vertex07, cert21_ordinary07, cert21_vertex08, cert21_ordinary08, cert21_vertex09, cert21_ordinary09, cert21_vertex10, cert21_ordinary10, cert21_vertex11, cert21_ordinary11, cert21_vertex12, cert21_ordinary12, cert21_vertex13, cert21_ordinary13, cert21_vertex14, cert21_ordinary14, cert21_vertex15, cert21_ordinary15, cert21_vertex16, cert21_ordinary16, cert21_vertex17, cert21_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid21
