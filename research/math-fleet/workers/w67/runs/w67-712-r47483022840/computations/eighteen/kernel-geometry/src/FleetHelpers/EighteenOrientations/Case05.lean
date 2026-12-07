prelude
import FleetHelpers.EighteenOrientations.Model02
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows05 : Word := #[444, 444, 232960, 101952, 101952, 101952, 29060, 258048, 258048, 160128, 160128, 160128, 63, 63, 63, 3651, 3651, 123]
def blocks05 : Word := #[3651, 444, 258048]
def counts05 : Word := #[81, 75, 66, 61, 55, 49, 36, 15, 9, 17, 13, 9, 0, 0, 0, 0, 0, 0]
theorem cert05_dim : dimensions ordinary02 rows05 blocks05 counts05 = true := by decide +kernel
theorem cert05_vertex00 : vertexGeometry rows05 blocks05 0 = true := by decide +kernel
theorem cert05_ordinary00 : ordinaryGeometry ordinary02 rows05 counts05 0 = true := by decide +kernel
theorem cert05_vertex01 : vertexGeometry rows05 blocks05 1 = true := by decide +kernel
theorem cert05_ordinary01 : ordinaryGeometry ordinary02 rows05 counts05 1 = true := by decide +kernel
theorem cert05_vertex02 : vertexGeometry rows05 blocks05 2 = true := by decide +kernel
theorem cert05_ordinary02 : ordinaryGeometry ordinary02 rows05 counts05 2 = true := by decide +kernel
theorem cert05_vertex03 : vertexGeometry rows05 blocks05 3 = true := by decide +kernel
theorem cert05_ordinary03 : ordinaryGeometry ordinary02 rows05 counts05 3 = true := by decide +kernel
theorem cert05_vertex04 : vertexGeometry rows05 blocks05 4 = true := by decide +kernel
theorem cert05_ordinary04 : ordinaryGeometry ordinary02 rows05 counts05 4 = true := by decide +kernel
theorem cert05_vertex05 : vertexGeometry rows05 blocks05 5 = true := by decide +kernel
theorem cert05_ordinary05 : ordinaryGeometry ordinary02 rows05 counts05 5 = true := by decide +kernel
theorem cert05_vertex06 : vertexGeometry rows05 blocks05 6 = true := by decide +kernel
theorem cert05_ordinary06 : ordinaryGeometry ordinary02 rows05 counts05 6 = true := by decide +kernel
theorem cert05_vertex07 : vertexGeometry rows05 blocks05 7 = true := by decide +kernel
theorem cert05_ordinary07 : ordinaryGeometry ordinary02 rows05 counts05 7 = true := by decide +kernel
theorem cert05_vertex08 : vertexGeometry rows05 blocks05 8 = true := by decide +kernel
theorem cert05_ordinary08 : ordinaryGeometry ordinary02 rows05 counts05 8 = true := by decide +kernel
theorem cert05_vertex09 : vertexGeometry rows05 blocks05 9 = true := by decide +kernel
theorem cert05_ordinary09 : ordinaryGeometry ordinary02 rows05 counts05 9 = true := by decide +kernel
theorem cert05_vertex10 : vertexGeometry rows05 blocks05 10 = true := by decide +kernel
theorem cert05_ordinary10 : ordinaryGeometry ordinary02 rows05 counts05 10 = true := by decide +kernel
theorem cert05_vertex11 : vertexGeometry rows05 blocks05 11 = true := by decide +kernel
theorem cert05_ordinary11 : ordinaryGeometry ordinary02 rows05 counts05 11 = true := by decide +kernel
theorem cert05_vertex12 : vertexGeometry rows05 blocks05 12 = true := by decide +kernel
theorem cert05_ordinary12 : ordinaryGeometry ordinary02 rows05 counts05 12 = true := by decide +kernel
theorem cert05_vertex13 : vertexGeometry rows05 blocks05 13 = true := by decide +kernel
theorem cert05_ordinary13 : ordinaryGeometry ordinary02 rows05 counts05 13 = true := by decide +kernel
theorem cert05_vertex14 : vertexGeometry rows05 blocks05 14 = true := by decide +kernel
theorem cert05_ordinary14 : ordinaryGeometry ordinary02 rows05 counts05 14 = true := by decide +kernel
theorem cert05_vertex15 : vertexGeometry rows05 blocks05 15 = true := by decide +kernel
theorem cert05_ordinary15 : ordinaryGeometry ordinary02 rows05 counts05 15 = true := by decide +kernel
theorem cert05_vertex16 : vertexGeometry rows05 blocks05 16 = true := by decide +kernel
theorem cert05_ordinary16 : ordinaryGeometry ordinary02 rows05 counts05 16 = true := by decide +kernel
theorem cert05_vertex17 : vertexGeometry rows05 blocks05 17 = true := by decide +kernel
theorem cert05_ordinary17 : ordinaryGeometry ordinary02 rows05 counts05 17 = true := by decide +kernel

def verified05 : Prop :=
    dimensions ordinary02 rows05 blocks05 counts05 = true ∧
    vertexGeometry rows05 blocks05 0 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 0 = true ∧
    vertexGeometry rows05 blocks05 1 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 1 = true ∧
    vertexGeometry rows05 blocks05 2 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 2 = true ∧
    vertexGeometry rows05 blocks05 3 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 3 = true ∧
    vertexGeometry rows05 blocks05 4 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 4 = true ∧
    vertexGeometry rows05 blocks05 5 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 5 = true ∧
    vertexGeometry rows05 blocks05 6 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 6 = true ∧
    vertexGeometry rows05 blocks05 7 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 7 = true ∧
    vertexGeometry rows05 blocks05 8 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 8 = true ∧
    vertexGeometry rows05 blocks05 9 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 9 = true ∧
    vertexGeometry rows05 blocks05 10 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 10 = true ∧
    vertexGeometry rows05 blocks05 11 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 11 = true ∧
    vertexGeometry rows05 blocks05 12 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 12 = true ∧
    vertexGeometry rows05 blocks05 13 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 13 = true ∧
    vertexGeometry rows05 blocks05 14 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 14 = true ∧
    vertexGeometry rows05 blocks05 15 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 15 = true ∧
    vertexGeometry rows05 blocks05 16 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 16 = true ∧
    vertexGeometry rows05 blocks05 17 = true ∧
    ordinaryGeometry ordinary02 rows05 counts05 17 = true
theorem valid05 : verified05 :=
  ⟨cert05_dim, cert05_vertex00, cert05_ordinary00, cert05_vertex01, cert05_ordinary01, cert05_vertex02, cert05_ordinary02, cert05_vertex03, cert05_ordinary03, cert05_vertex04, cert05_ordinary04, cert05_vertex05, cert05_ordinary05, cert05_vertex06, cert05_ordinary06, cert05_vertex07, cert05_ordinary07, cert05_vertex08, cert05_ordinary08, cert05_vertex09, cert05_ordinary09, cert05_vertex10, cert05_ordinary10, cert05_vertex11, cert05_ordinary11, cert05_vertex12, cert05_ordinary12, cert05_vertex13, cert05_ordinary13, cert05_vertex14, cert05_ordinary14, cert05_vertex15, cert05_ordinary15, cert05_vertex16, cert05_ordinary16, cert05_vertex17, cert05_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid05
