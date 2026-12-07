prelude
import FleetHelpers.EighteenOrientations.Model13
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows27 : Word := #[82040, 82040, 82040, 8064, 8064, 8064, 8064, 229383, 212999, 172039, 172039, 172039, 172039, 504, 16000, 16760, 48640, 82040]
def blocks27 : Word := #[172039, 82040, 8064]
def counts27 : Word := #[81, 75, 69, 51, 45, 39, 33, 26, 26, 13, 10, 7, 4, 4, 2, 1, 0, 0]
theorem cert27_dim : dimensions ordinary13 rows27 blocks27 counts27 = true := by decide +kernel
theorem cert27_vertex00 : vertexGeometry rows27 blocks27 0 = true := by decide +kernel
theorem cert27_ordinary00 : ordinaryGeometry ordinary13 rows27 counts27 0 = true := by decide +kernel
theorem cert27_vertex01 : vertexGeometry rows27 blocks27 1 = true := by decide +kernel
theorem cert27_ordinary01 : ordinaryGeometry ordinary13 rows27 counts27 1 = true := by decide +kernel
theorem cert27_vertex02 : vertexGeometry rows27 blocks27 2 = true := by decide +kernel
theorem cert27_ordinary02 : ordinaryGeometry ordinary13 rows27 counts27 2 = true := by decide +kernel
theorem cert27_vertex03 : vertexGeometry rows27 blocks27 3 = true := by decide +kernel
theorem cert27_ordinary03 : ordinaryGeometry ordinary13 rows27 counts27 3 = true := by decide +kernel
theorem cert27_vertex04 : vertexGeometry rows27 blocks27 4 = true := by decide +kernel
theorem cert27_ordinary04 : ordinaryGeometry ordinary13 rows27 counts27 4 = true := by decide +kernel
theorem cert27_vertex05 : vertexGeometry rows27 blocks27 5 = true := by decide +kernel
theorem cert27_ordinary05 : ordinaryGeometry ordinary13 rows27 counts27 5 = true := by decide +kernel
theorem cert27_vertex06 : vertexGeometry rows27 blocks27 6 = true := by decide +kernel
theorem cert27_ordinary06 : ordinaryGeometry ordinary13 rows27 counts27 6 = true := by decide +kernel
theorem cert27_vertex07 : vertexGeometry rows27 blocks27 7 = true := by decide +kernel
theorem cert27_ordinary07 : ordinaryGeometry ordinary13 rows27 counts27 7 = true := by decide +kernel
theorem cert27_vertex08 : vertexGeometry rows27 blocks27 8 = true := by decide +kernel
theorem cert27_ordinary08 : ordinaryGeometry ordinary13 rows27 counts27 8 = true := by decide +kernel
theorem cert27_vertex09 : vertexGeometry rows27 blocks27 9 = true := by decide +kernel
theorem cert27_ordinary09 : ordinaryGeometry ordinary13 rows27 counts27 9 = true := by decide +kernel
theorem cert27_vertex10 : vertexGeometry rows27 blocks27 10 = true := by decide +kernel
theorem cert27_ordinary10 : ordinaryGeometry ordinary13 rows27 counts27 10 = true := by decide +kernel
theorem cert27_vertex11 : vertexGeometry rows27 blocks27 11 = true := by decide +kernel
theorem cert27_ordinary11 : ordinaryGeometry ordinary13 rows27 counts27 11 = true := by decide +kernel
theorem cert27_vertex12 : vertexGeometry rows27 blocks27 12 = true := by decide +kernel
theorem cert27_ordinary12 : ordinaryGeometry ordinary13 rows27 counts27 12 = true := by decide +kernel
theorem cert27_vertex13 : vertexGeometry rows27 blocks27 13 = true := by decide +kernel
theorem cert27_ordinary13 : ordinaryGeometry ordinary13 rows27 counts27 13 = true := by decide +kernel
theorem cert27_vertex14 : vertexGeometry rows27 blocks27 14 = true := by decide +kernel
theorem cert27_ordinary14 : ordinaryGeometry ordinary13 rows27 counts27 14 = true := by decide +kernel
theorem cert27_vertex15 : vertexGeometry rows27 blocks27 15 = true := by decide +kernel
theorem cert27_ordinary15 : ordinaryGeometry ordinary13 rows27 counts27 15 = true := by decide +kernel
theorem cert27_vertex16 : vertexGeometry rows27 blocks27 16 = true := by decide +kernel
theorem cert27_ordinary16 : ordinaryGeometry ordinary13 rows27 counts27 16 = true := by decide +kernel
theorem cert27_vertex17 : vertexGeometry rows27 blocks27 17 = true := by decide +kernel
theorem cert27_ordinary17 : ordinaryGeometry ordinary13 rows27 counts27 17 = true := by decide +kernel

def verified27 : Prop :=
    dimensions ordinary13 rows27 blocks27 counts27 = true ∧
    vertexGeometry rows27 blocks27 0 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 0 = true ∧
    vertexGeometry rows27 blocks27 1 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 1 = true ∧
    vertexGeometry rows27 blocks27 2 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 2 = true ∧
    vertexGeometry rows27 blocks27 3 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 3 = true ∧
    vertexGeometry rows27 blocks27 4 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 4 = true ∧
    vertexGeometry rows27 blocks27 5 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 5 = true ∧
    vertexGeometry rows27 blocks27 6 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 6 = true ∧
    vertexGeometry rows27 blocks27 7 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 7 = true ∧
    vertexGeometry rows27 blocks27 8 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 8 = true ∧
    vertexGeometry rows27 blocks27 9 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 9 = true ∧
    vertexGeometry rows27 blocks27 10 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 10 = true ∧
    vertexGeometry rows27 blocks27 11 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 11 = true ∧
    vertexGeometry rows27 blocks27 12 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 12 = true ∧
    vertexGeometry rows27 blocks27 13 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 13 = true ∧
    vertexGeometry rows27 blocks27 14 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 14 = true ∧
    vertexGeometry rows27 blocks27 15 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 15 = true ∧
    vertexGeometry rows27 blocks27 16 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 16 = true ∧
    vertexGeometry rows27 blocks27 17 = true ∧
    ordinaryGeometry ordinary13 rows27 counts27 17 = true
theorem valid27 : verified27 :=
  ⟨cert27_dim, cert27_vertex00, cert27_ordinary00, cert27_vertex01, cert27_ordinary01, cert27_vertex02, cert27_ordinary02, cert27_vertex03, cert27_ordinary03, cert27_vertex04, cert27_ordinary04, cert27_vertex05, cert27_ordinary05, cert27_vertex06, cert27_ordinary06, cert27_vertex07, cert27_ordinary07, cert27_vertex08, cert27_ordinary08, cert27_vertex09, cert27_ordinary09, cert27_vertex10, cert27_ordinary10, cert27_vertex11, cert27_ordinary11, cert27_vertex12, cert27_ordinary12, cert27_vertex13, cert27_ordinary13, cert27_vertex14, cert27_ordinary14, cert27_vertex15, cert27_ordinary15, cert27_vertex16, cert27_ordinary16, cert27_vertex17, cert27_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid27
