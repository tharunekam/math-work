prelude
import FleetHelpers.EighteenOrientations.Model07
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows15 : Word := #[498, 123264, 253953, 253953, 7182, 7182, 7182, 7692, 7692, 126, 188929, 188929, 188929, 66032, 66032, 66032, 138753, 498]
def blocks15 : Word := #[188929, 7182, 66032]
def counts15 : Word := #[81, 70, 63, 58, 44, 41, 38, 31, 27, 6, 11, 7, 3, 3, 2, 1, 0, 0]
theorem cert15_dim : dimensions ordinary07 rows15 blocks15 counts15 = true := by decide +kernel
theorem cert15_vertex00 : vertexGeometry rows15 blocks15 0 = true := by decide +kernel
theorem cert15_ordinary00 : ordinaryGeometry ordinary07 rows15 counts15 0 = true := by decide +kernel
theorem cert15_vertex01 : vertexGeometry rows15 blocks15 1 = true := by decide +kernel
theorem cert15_ordinary01 : ordinaryGeometry ordinary07 rows15 counts15 1 = true := by decide +kernel
theorem cert15_vertex02 : vertexGeometry rows15 blocks15 2 = true := by decide +kernel
theorem cert15_ordinary02 : ordinaryGeometry ordinary07 rows15 counts15 2 = true := by decide +kernel
theorem cert15_vertex03 : vertexGeometry rows15 blocks15 3 = true := by decide +kernel
theorem cert15_ordinary03 : ordinaryGeometry ordinary07 rows15 counts15 3 = true := by decide +kernel
theorem cert15_vertex04 : vertexGeometry rows15 blocks15 4 = true := by decide +kernel
theorem cert15_ordinary04 : ordinaryGeometry ordinary07 rows15 counts15 4 = true := by decide +kernel
theorem cert15_vertex05 : vertexGeometry rows15 blocks15 5 = true := by decide +kernel
theorem cert15_ordinary05 : ordinaryGeometry ordinary07 rows15 counts15 5 = true := by decide +kernel
theorem cert15_vertex06 : vertexGeometry rows15 blocks15 6 = true := by decide +kernel
theorem cert15_ordinary06 : ordinaryGeometry ordinary07 rows15 counts15 6 = true := by decide +kernel
theorem cert15_vertex07 : vertexGeometry rows15 blocks15 7 = true := by decide +kernel
theorem cert15_ordinary07 : ordinaryGeometry ordinary07 rows15 counts15 7 = true := by decide +kernel
theorem cert15_vertex08 : vertexGeometry rows15 blocks15 8 = true := by decide +kernel
theorem cert15_ordinary08 : ordinaryGeometry ordinary07 rows15 counts15 8 = true := by decide +kernel
theorem cert15_vertex09 : vertexGeometry rows15 blocks15 9 = true := by decide +kernel
theorem cert15_ordinary09 : ordinaryGeometry ordinary07 rows15 counts15 9 = true := by decide +kernel
theorem cert15_vertex10 : vertexGeometry rows15 blocks15 10 = true := by decide +kernel
theorem cert15_ordinary10 : ordinaryGeometry ordinary07 rows15 counts15 10 = true := by decide +kernel
theorem cert15_vertex11 : vertexGeometry rows15 blocks15 11 = true := by decide +kernel
theorem cert15_ordinary11 : ordinaryGeometry ordinary07 rows15 counts15 11 = true := by decide +kernel
theorem cert15_vertex12 : vertexGeometry rows15 blocks15 12 = true := by decide +kernel
theorem cert15_ordinary12 : ordinaryGeometry ordinary07 rows15 counts15 12 = true := by decide +kernel
theorem cert15_vertex13 : vertexGeometry rows15 blocks15 13 = true := by decide +kernel
theorem cert15_ordinary13 : ordinaryGeometry ordinary07 rows15 counts15 13 = true := by decide +kernel
theorem cert15_vertex14 : vertexGeometry rows15 blocks15 14 = true := by decide +kernel
theorem cert15_ordinary14 : ordinaryGeometry ordinary07 rows15 counts15 14 = true := by decide +kernel
theorem cert15_vertex15 : vertexGeometry rows15 blocks15 15 = true := by decide +kernel
theorem cert15_ordinary15 : ordinaryGeometry ordinary07 rows15 counts15 15 = true := by decide +kernel
theorem cert15_vertex16 : vertexGeometry rows15 blocks15 16 = true := by decide +kernel
theorem cert15_ordinary16 : ordinaryGeometry ordinary07 rows15 counts15 16 = true := by decide +kernel
theorem cert15_vertex17 : vertexGeometry rows15 blocks15 17 = true := by decide +kernel
theorem cert15_ordinary17 : ordinaryGeometry ordinary07 rows15 counts15 17 = true := by decide +kernel

def verified15 : Prop :=
    dimensions ordinary07 rows15 blocks15 counts15 = true ∧
    vertexGeometry rows15 blocks15 0 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 0 = true ∧
    vertexGeometry rows15 blocks15 1 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 1 = true ∧
    vertexGeometry rows15 blocks15 2 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 2 = true ∧
    vertexGeometry rows15 blocks15 3 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 3 = true ∧
    vertexGeometry rows15 blocks15 4 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 4 = true ∧
    vertexGeometry rows15 blocks15 5 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 5 = true ∧
    vertexGeometry rows15 blocks15 6 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 6 = true ∧
    vertexGeometry rows15 blocks15 7 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 7 = true ∧
    vertexGeometry rows15 blocks15 8 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 8 = true ∧
    vertexGeometry rows15 blocks15 9 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 9 = true ∧
    vertexGeometry rows15 blocks15 10 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 10 = true ∧
    vertexGeometry rows15 blocks15 11 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 11 = true ∧
    vertexGeometry rows15 blocks15 12 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 12 = true ∧
    vertexGeometry rows15 blocks15 13 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 13 = true ∧
    vertexGeometry rows15 blocks15 14 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 14 = true ∧
    vertexGeometry rows15 blocks15 15 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 15 = true ∧
    vertexGeometry rows15 blocks15 16 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 16 = true ∧
    vertexGeometry rows15 blocks15 17 = true ∧
    ordinaryGeometry ordinary07 rows15 counts15 17 = true
theorem valid15 : verified15 :=
  ⟨cert15_dim, cert15_vertex00, cert15_ordinary00, cert15_vertex01, cert15_ordinary01, cert15_vertex02, cert15_ordinary02, cert15_vertex03, cert15_ordinary03, cert15_vertex04, cert15_ordinary04, cert15_vertex05, cert15_ordinary05, cert15_vertex06, cert15_ordinary06, cert15_vertex07, cert15_ordinary07, cert15_vertex08, cert15_ordinary08, cert15_vertex09, cert15_ordinary09, cert15_vertex10, cert15_ordinary10, cert15_vertex11, cert15_ordinary11, cert15_vertex12, cert15_ordinary12, cert15_vertex13, cert15_ordinary13, cert15_vertex14, cert15_ordinary14, cert15_vertex15, cert15_ordinary15, cert15_vertex16, cert15_ordinary16, cert15_vertex17, cert15_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid15
