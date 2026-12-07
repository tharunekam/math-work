prelude
import FleetHelpers.EighteenOrientations.Model12
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows25 : Word := #[6264, 6264, 6264, 26496, 26496, 26496, 26496, 229383, 229383, 229383, 229383, 98424, 98424, 8064, 8064, 155655, 155655, 6264]
def blocks25 : Word := #[155655, 98424, 8064]
def counts25 : Word := #[81, 75, 69, 51, 45, 39, 33, 22, 19, 16, 13, 11, 9, 1, 1, 1, 0, 0]
theorem cert25_dim : dimensions ordinary12 rows25 blocks25 counts25 = true := by decide +kernel
theorem cert25_vertex00 : vertexGeometry rows25 blocks25 0 = true := by decide +kernel
theorem cert25_ordinary00 : ordinaryGeometry ordinary12 rows25 counts25 0 = true := by decide +kernel
theorem cert25_vertex01 : vertexGeometry rows25 blocks25 1 = true := by decide +kernel
theorem cert25_ordinary01 : ordinaryGeometry ordinary12 rows25 counts25 1 = true := by decide +kernel
theorem cert25_vertex02 : vertexGeometry rows25 blocks25 2 = true := by decide +kernel
theorem cert25_ordinary02 : ordinaryGeometry ordinary12 rows25 counts25 2 = true := by decide +kernel
theorem cert25_vertex03 : vertexGeometry rows25 blocks25 3 = true := by decide +kernel
theorem cert25_ordinary03 : ordinaryGeometry ordinary12 rows25 counts25 3 = true := by decide +kernel
theorem cert25_vertex04 : vertexGeometry rows25 blocks25 4 = true := by decide +kernel
theorem cert25_ordinary04 : ordinaryGeometry ordinary12 rows25 counts25 4 = true := by decide +kernel
theorem cert25_vertex05 : vertexGeometry rows25 blocks25 5 = true := by decide +kernel
theorem cert25_ordinary05 : ordinaryGeometry ordinary12 rows25 counts25 5 = true := by decide +kernel
theorem cert25_vertex06 : vertexGeometry rows25 blocks25 6 = true := by decide +kernel
theorem cert25_ordinary06 : ordinaryGeometry ordinary12 rows25 counts25 6 = true := by decide +kernel
theorem cert25_vertex07 : vertexGeometry rows25 blocks25 7 = true := by decide +kernel
theorem cert25_ordinary07 : ordinaryGeometry ordinary12 rows25 counts25 7 = true := by decide +kernel
theorem cert25_vertex08 : vertexGeometry rows25 blocks25 8 = true := by decide +kernel
theorem cert25_ordinary08 : ordinaryGeometry ordinary12 rows25 counts25 8 = true := by decide +kernel
theorem cert25_vertex09 : vertexGeometry rows25 blocks25 9 = true := by decide +kernel
theorem cert25_ordinary09 : ordinaryGeometry ordinary12 rows25 counts25 9 = true := by decide +kernel
theorem cert25_vertex10 : vertexGeometry rows25 blocks25 10 = true := by decide +kernel
theorem cert25_ordinary10 : ordinaryGeometry ordinary12 rows25 counts25 10 = true := by decide +kernel
theorem cert25_vertex11 : vertexGeometry rows25 blocks25 11 = true := by decide +kernel
theorem cert25_ordinary11 : ordinaryGeometry ordinary12 rows25 counts25 11 = true := by decide +kernel
theorem cert25_vertex12 : vertexGeometry rows25 blocks25 12 = true := by decide +kernel
theorem cert25_ordinary12 : ordinaryGeometry ordinary12 rows25 counts25 12 = true := by decide +kernel
theorem cert25_vertex13 : vertexGeometry rows25 blocks25 13 = true := by decide +kernel
theorem cert25_ordinary13 : ordinaryGeometry ordinary12 rows25 counts25 13 = true := by decide +kernel
theorem cert25_vertex14 : vertexGeometry rows25 blocks25 14 = true := by decide +kernel
theorem cert25_ordinary14 : ordinaryGeometry ordinary12 rows25 counts25 14 = true := by decide +kernel
theorem cert25_vertex15 : vertexGeometry rows25 blocks25 15 = true := by decide +kernel
theorem cert25_ordinary15 : ordinaryGeometry ordinary12 rows25 counts25 15 = true := by decide +kernel
theorem cert25_vertex16 : vertexGeometry rows25 blocks25 16 = true := by decide +kernel
theorem cert25_ordinary16 : ordinaryGeometry ordinary12 rows25 counts25 16 = true := by decide +kernel
theorem cert25_vertex17 : vertexGeometry rows25 blocks25 17 = true := by decide +kernel
theorem cert25_ordinary17 : ordinaryGeometry ordinary12 rows25 counts25 17 = true := by decide +kernel

def verified25 : Prop :=
    dimensions ordinary12 rows25 blocks25 counts25 = true ∧
    vertexGeometry rows25 blocks25 0 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 0 = true ∧
    vertexGeometry rows25 blocks25 1 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 1 = true ∧
    vertexGeometry rows25 blocks25 2 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 2 = true ∧
    vertexGeometry rows25 blocks25 3 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 3 = true ∧
    vertexGeometry rows25 blocks25 4 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 4 = true ∧
    vertexGeometry rows25 blocks25 5 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 5 = true ∧
    vertexGeometry rows25 blocks25 6 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 6 = true ∧
    vertexGeometry rows25 blocks25 7 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 7 = true ∧
    vertexGeometry rows25 blocks25 8 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 8 = true ∧
    vertexGeometry rows25 blocks25 9 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 9 = true ∧
    vertexGeometry rows25 blocks25 10 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 10 = true ∧
    vertexGeometry rows25 blocks25 11 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 11 = true ∧
    vertexGeometry rows25 blocks25 12 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 12 = true ∧
    vertexGeometry rows25 blocks25 13 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 13 = true ∧
    vertexGeometry rows25 blocks25 14 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 14 = true ∧
    vertexGeometry rows25 blocks25 15 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 15 = true ∧
    vertexGeometry rows25 blocks25 16 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 16 = true ∧
    vertexGeometry rows25 blocks25 17 = true ∧
    ordinaryGeometry ordinary12 rows25 counts25 17 = true
theorem valid25 : verified25 :=
  ⟨cert25_dim, cert25_vertex00, cert25_ordinary00, cert25_vertex01, cert25_ordinary01, cert25_vertex02, cert25_ordinary02, cert25_vertex03, cert25_ordinary03, cert25_vertex04, cert25_ordinary04, cert25_vertex05, cert25_ordinary05, cert25_vertex06, cert25_ordinary06, cert25_vertex07, cert25_ordinary07, cert25_vertex08, cert25_ordinary08, cert25_vertex09, cert25_ordinary09, cert25_vertex10, cert25_ordinary10, cert25_vertex11, cert25_ordinary11, cert25_vertex12, cert25_ordinary12, cert25_vertex13, cert25_ordinary13, cert25_vertex14, cert25_ordinary14, cert25_vertex15, cert25_ordinary15, cert25_vertex16, cert25_ordinary16, cert25_vertex17, cert25_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid25
