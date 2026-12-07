prelude
import FleetHelpers.EighteenOrientations.Model07
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows14 : Word := #[498, 123264, 253953, 253953, 7182, 82384, 7182, 7692, 7692, 126, 6190, 188929, 188929, 66032, 173569, 66032, 138753, 498]
def blocks14 : Word := #[173569, 6190, 82384]
def counts14 : Word := #[81, 70, 63, 58, 44, 41, 38, 31, 27, 6, 11, 7, 3, 3, 2, 1, 0, 0]
theorem cert14_dim : dimensions ordinary07 rows14 blocks14 counts14 = true := by decide +kernel
theorem cert14_vertex00 : vertexGeometry rows14 blocks14 0 = true := by decide +kernel
theorem cert14_ordinary00 : ordinaryGeometry ordinary07 rows14 counts14 0 = true := by decide +kernel
theorem cert14_vertex01 : vertexGeometry rows14 blocks14 1 = true := by decide +kernel
theorem cert14_ordinary01 : ordinaryGeometry ordinary07 rows14 counts14 1 = true := by decide +kernel
theorem cert14_vertex02 : vertexGeometry rows14 blocks14 2 = true := by decide +kernel
theorem cert14_ordinary02 : ordinaryGeometry ordinary07 rows14 counts14 2 = true := by decide +kernel
theorem cert14_vertex03 : vertexGeometry rows14 blocks14 3 = true := by decide +kernel
theorem cert14_ordinary03 : ordinaryGeometry ordinary07 rows14 counts14 3 = true := by decide +kernel
theorem cert14_vertex04 : vertexGeometry rows14 blocks14 4 = true := by decide +kernel
theorem cert14_ordinary04 : ordinaryGeometry ordinary07 rows14 counts14 4 = true := by decide +kernel
theorem cert14_vertex05 : vertexGeometry rows14 blocks14 5 = true := by decide +kernel
theorem cert14_ordinary05 : ordinaryGeometry ordinary07 rows14 counts14 5 = true := by decide +kernel
theorem cert14_vertex06 : vertexGeometry rows14 blocks14 6 = true := by decide +kernel
theorem cert14_ordinary06 : ordinaryGeometry ordinary07 rows14 counts14 6 = true := by decide +kernel
theorem cert14_vertex07 : vertexGeometry rows14 blocks14 7 = true := by decide +kernel
theorem cert14_ordinary07 : ordinaryGeometry ordinary07 rows14 counts14 7 = true := by decide +kernel
theorem cert14_vertex08 : vertexGeometry rows14 blocks14 8 = true := by decide +kernel
theorem cert14_ordinary08 : ordinaryGeometry ordinary07 rows14 counts14 8 = true := by decide +kernel
theorem cert14_vertex09 : vertexGeometry rows14 blocks14 9 = true := by decide +kernel
theorem cert14_ordinary09 : ordinaryGeometry ordinary07 rows14 counts14 9 = true := by decide +kernel
theorem cert14_vertex10 : vertexGeometry rows14 blocks14 10 = true := by decide +kernel
theorem cert14_ordinary10 : ordinaryGeometry ordinary07 rows14 counts14 10 = true := by decide +kernel
theorem cert14_vertex11 : vertexGeometry rows14 blocks14 11 = true := by decide +kernel
theorem cert14_ordinary11 : ordinaryGeometry ordinary07 rows14 counts14 11 = true := by decide +kernel
theorem cert14_vertex12 : vertexGeometry rows14 blocks14 12 = true := by decide +kernel
theorem cert14_ordinary12 : ordinaryGeometry ordinary07 rows14 counts14 12 = true := by decide +kernel
theorem cert14_vertex13 : vertexGeometry rows14 blocks14 13 = true := by decide +kernel
theorem cert14_ordinary13 : ordinaryGeometry ordinary07 rows14 counts14 13 = true := by decide +kernel
theorem cert14_vertex14 : vertexGeometry rows14 blocks14 14 = true := by decide +kernel
theorem cert14_ordinary14 : ordinaryGeometry ordinary07 rows14 counts14 14 = true := by decide +kernel
theorem cert14_vertex15 : vertexGeometry rows14 blocks14 15 = true := by decide +kernel
theorem cert14_ordinary15 : ordinaryGeometry ordinary07 rows14 counts14 15 = true := by decide +kernel
theorem cert14_vertex16 : vertexGeometry rows14 blocks14 16 = true := by decide +kernel
theorem cert14_ordinary16 : ordinaryGeometry ordinary07 rows14 counts14 16 = true := by decide +kernel
theorem cert14_vertex17 : vertexGeometry rows14 blocks14 17 = true := by decide +kernel
theorem cert14_ordinary17 : ordinaryGeometry ordinary07 rows14 counts14 17 = true := by decide +kernel

def verified14 : Prop :=
    dimensions ordinary07 rows14 blocks14 counts14 = true ∧
    vertexGeometry rows14 blocks14 0 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 0 = true ∧
    vertexGeometry rows14 blocks14 1 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 1 = true ∧
    vertexGeometry rows14 blocks14 2 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 2 = true ∧
    vertexGeometry rows14 blocks14 3 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 3 = true ∧
    vertexGeometry rows14 blocks14 4 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 4 = true ∧
    vertexGeometry rows14 blocks14 5 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 5 = true ∧
    vertexGeometry rows14 blocks14 6 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 6 = true ∧
    vertexGeometry rows14 blocks14 7 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 7 = true ∧
    vertexGeometry rows14 blocks14 8 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 8 = true ∧
    vertexGeometry rows14 blocks14 9 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 9 = true ∧
    vertexGeometry rows14 blocks14 10 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 10 = true ∧
    vertexGeometry rows14 blocks14 11 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 11 = true ∧
    vertexGeometry rows14 blocks14 12 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 12 = true ∧
    vertexGeometry rows14 blocks14 13 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 13 = true ∧
    vertexGeometry rows14 blocks14 14 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 14 = true ∧
    vertexGeometry rows14 blocks14 15 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 15 = true ∧
    vertexGeometry rows14 blocks14 16 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 16 = true ∧
    vertexGeometry rows14 blocks14 17 = true ∧
    ordinaryGeometry ordinary07 rows14 counts14 17 = true
theorem valid14 : verified14 :=
  ⟨cert14_dim, cert14_vertex00, cert14_ordinary00, cert14_vertex01, cert14_ordinary01, cert14_vertex02, cert14_ordinary02, cert14_vertex03, cert14_ordinary03, cert14_vertex04, cert14_ordinary04, cert14_vertex05, cert14_ordinary05, cert14_vertex06, cert14_ordinary06, cert14_vertex07, cert14_ordinary07, cert14_vertex08, cert14_ordinary08, cert14_vertex09, cert14_ordinary09, cert14_vertex10, cert14_ordinary10, cert14_vertex11, cert14_ordinary11, cert14_vertex12, cert14_ordinary12, cert14_vertex13, cert14_ordinary13, cert14_vertex14, cert14_ordinary14, cert14_vertex15, cert14_ordinary15, cert14_vertex16, cert14_ordinary16, cert14_vertex17, cert14_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid14
