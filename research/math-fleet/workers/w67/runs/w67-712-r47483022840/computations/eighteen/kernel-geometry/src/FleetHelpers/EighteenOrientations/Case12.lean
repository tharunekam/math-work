prelude
import FleetHelpers.EighteenOrientations.Model06
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows12 : Word := #[4592, 138753, 142849, 142849, 114702, 114702, 7728, 33102, 7728, 7344, 253953, 253953, 122892, 498, 462, 221697, 462, 4592]
def blocks12 : Word := #[221697, 33102, 7344]
def counts12 : Word := #[81, 70, 64, 59, 41, 38, 37, 33, 29, 15, 10, 5, 4, 0, 0, 0, 0, 0]
theorem cert12_dim : dimensions ordinary06 rows12 blocks12 counts12 = true := by decide +kernel
theorem cert12_vertex00 : vertexGeometry rows12 blocks12 0 = true := by decide +kernel
theorem cert12_ordinary00 : ordinaryGeometry ordinary06 rows12 counts12 0 = true := by decide +kernel
theorem cert12_vertex01 : vertexGeometry rows12 blocks12 1 = true := by decide +kernel
theorem cert12_ordinary01 : ordinaryGeometry ordinary06 rows12 counts12 1 = true := by decide +kernel
theorem cert12_vertex02 : vertexGeometry rows12 blocks12 2 = true := by decide +kernel
theorem cert12_ordinary02 : ordinaryGeometry ordinary06 rows12 counts12 2 = true := by decide +kernel
theorem cert12_vertex03 : vertexGeometry rows12 blocks12 3 = true := by decide +kernel
theorem cert12_ordinary03 : ordinaryGeometry ordinary06 rows12 counts12 3 = true := by decide +kernel
theorem cert12_vertex04 : vertexGeometry rows12 blocks12 4 = true := by decide +kernel
theorem cert12_ordinary04 : ordinaryGeometry ordinary06 rows12 counts12 4 = true := by decide +kernel
theorem cert12_vertex05 : vertexGeometry rows12 blocks12 5 = true := by decide +kernel
theorem cert12_ordinary05 : ordinaryGeometry ordinary06 rows12 counts12 5 = true := by decide +kernel
theorem cert12_vertex06 : vertexGeometry rows12 blocks12 6 = true := by decide +kernel
theorem cert12_ordinary06 : ordinaryGeometry ordinary06 rows12 counts12 6 = true := by decide +kernel
theorem cert12_vertex07 : vertexGeometry rows12 blocks12 7 = true := by decide +kernel
theorem cert12_ordinary07 : ordinaryGeometry ordinary06 rows12 counts12 7 = true := by decide +kernel
theorem cert12_vertex08 : vertexGeometry rows12 blocks12 8 = true := by decide +kernel
theorem cert12_ordinary08 : ordinaryGeometry ordinary06 rows12 counts12 8 = true := by decide +kernel
theorem cert12_vertex09 : vertexGeometry rows12 blocks12 9 = true := by decide +kernel
theorem cert12_ordinary09 : ordinaryGeometry ordinary06 rows12 counts12 9 = true := by decide +kernel
theorem cert12_vertex10 : vertexGeometry rows12 blocks12 10 = true := by decide +kernel
theorem cert12_ordinary10 : ordinaryGeometry ordinary06 rows12 counts12 10 = true := by decide +kernel
theorem cert12_vertex11 : vertexGeometry rows12 blocks12 11 = true := by decide +kernel
theorem cert12_ordinary11 : ordinaryGeometry ordinary06 rows12 counts12 11 = true := by decide +kernel
theorem cert12_vertex12 : vertexGeometry rows12 blocks12 12 = true := by decide +kernel
theorem cert12_ordinary12 : ordinaryGeometry ordinary06 rows12 counts12 12 = true := by decide +kernel
theorem cert12_vertex13 : vertexGeometry rows12 blocks12 13 = true := by decide +kernel
theorem cert12_ordinary13 : ordinaryGeometry ordinary06 rows12 counts12 13 = true := by decide +kernel
theorem cert12_vertex14 : vertexGeometry rows12 blocks12 14 = true := by decide +kernel
theorem cert12_ordinary14 : ordinaryGeometry ordinary06 rows12 counts12 14 = true := by decide +kernel
theorem cert12_vertex15 : vertexGeometry rows12 blocks12 15 = true := by decide +kernel
theorem cert12_ordinary15 : ordinaryGeometry ordinary06 rows12 counts12 15 = true := by decide +kernel
theorem cert12_vertex16 : vertexGeometry rows12 blocks12 16 = true := by decide +kernel
theorem cert12_ordinary16 : ordinaryGeometry ordinary06 rows12 counts12 16 = true := by decide +kernel
theorem cert12_vertex17 : vertexGeometry rows12 blocks12 17 = true := by decide +kernel
theorem cert12_ordinary17 : ordinaryGeometry ordinary06 rows12 counts12 17 = true := by decide +kernel

def verified12 : Prop :=
    dimensions ordinary06 rows12 blocks12 counts12 = true ∧
    vertexGeometry rows12 blocks12 0 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 0 = true ∧
    vertexGeometry rows12 blocks12 1 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 1 = true ∧
    vertexGeometry rows12 blocks12 2 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 2 = true ∧
    vertexGeometry rows12 blocks12 3 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 3 = true ∧
    vertexGeometry rows12 blocks12 4 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 4 = true ∧
    vertexGeometry rows12 blocks12 5 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 5 = true ∧
    vertexGeometry rows12 blocks12 6 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 6 = true ∧
    vertexGeometry rows12 blocks12 7 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 7 = true ∧
    vertexGeometry rows12 blocks12 8 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 8 = true ∧
    vertexGeometry rows12 blocks12 9 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 9 = true ∧
    vertexGeometry rows12 blocks12 10 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 10 = true ∧
    vertexGeometry rows12 blocks12 11 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 11 = true ∧
    vertexGeometry rows12 blocks12 12 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 12 = true ∧
    vertexGeometry rows12 blocks12 13 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 13 = true ∧
    vertexGeometry rows12 blocks12 14 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 14 = true ∧
    vertexGeometry rows12 blocks12 15 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 15 = true ∧
    vertexGeometry rows12 blocks12 16 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 16 = true ∧
    vertexGeometry rows12 blocks12 17 = true ∧
    ordinaryGeometry ordinary06 rows12 counts12 17 = true
theorem valid12 : verified12 :=
  ⟨cert12_dim, cert12_vertex00, cert12_ordinary00, cert12_vertex01, cert12_ordinary01, cert12_vertex02, cert12_ordinary02, cert12_vertex03, cert12_ordinary03, cert12_vertex04, cert12_ordinary04, cert12_vertex05, cert12_ordinary05, cert12_vertex06, cert12_ordinary06, cert12_vertex07, cert12_ordinary07, cert12_vertex08, cert12_ordinary08, cert12_vertex09, cert12_ordinary09, cert12_vertex10, cert12_ordinary10, cert12_vertex11, cert12_ordinary11, cert12_vertex12, cert12_ordinary12, cert12_vertex13, cert12_ordinary13, cert12_vertex14, cert12_ordinary14, cert12_vertex15, cert12_ordinary15, cert12_vertex16, cert12_ordinary16, cert12_vertex17, cert12_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid12
