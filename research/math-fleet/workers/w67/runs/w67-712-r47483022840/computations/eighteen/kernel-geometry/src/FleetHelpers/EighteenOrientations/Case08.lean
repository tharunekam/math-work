prelude
import FleetHelpers.EighteenOrientations.Model04
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows08 : Word := #[145152, 137088, 114755, 12036, 32875, 12036, 143104, 125, 11796, 249984, 249984, 114819, 2172, 118914, 123, 217472, 123, 10300]
def blocks08 : Word := #[32875, 11796, 217472]
def counts08 : Word := #[81, 74, 60, 58, 53, 48, 39, 13, 20, 15, 10, 11, 1, 3, 0, 0, 0, 0]
theorem cert08_dim : dimensions ordinary04 rows08 blocks08 counts08 = true := by decide +kernel
theorem cert08_vertex00 : vertexGeometry rows08 blocks08 0 = true := by decide +kernel
theorem cert08_ordinary00 : ordinaryGeometry ordinary04 rows08 counts08 0 = true := by decide +kernel
theorem cert08_vertex01 : vertexGeometry rows08 blocks08 1 = true := by decide +kernel
theorem cert08_ordinary01 : ordinaryGeometry ordinary04 rows08 counts08 1 = true := by decide +kernel
theorem cert08_vertex02 : vertexGeometry rows08 blocks08 2 = true := by decide +kernel
theorem cert08_ordinary02 : ordinaryGeometry ordinary04 rows08 counts08 2 = true := by decide +kernel
theorem cert08_vertex03 : vertexGeometry rows08 blocks08 3 = true := by decide +kernel
theorem cert08_ordinary03 : ordinaryGeometry ordinary04 rows08 counts08 3 = true := by decide +kernel
theorem cert08_vertex04 : vertexGeometry rows08 blocks08 4 = true := by decide +kernel
theorem cert08_ordinary04 : ordinaryGeometry ordinary04 rows08 counts08 4 = true := by decide +kernel
theorem cert08_vertex05 : vertexGeometry rows08 blocks08 5 = true := by decide +kernel
theorem cert08_ordinary05 : ordinaryGeometry ordinary04 rows08 counts08 5 = true := by decide +kernel
theorem cert08_vertex06 : vertexGeometry rows08 blocks08 6 = true := by decide +kernel
theorem cert08_ordinary06 : ordinaryGeometry ordinary04 rows08 counts08 6 = true := by decide +kernel
theorem cert08_vertex07 : vertexGeometry rows08 blocks08 7 = true := by decide +kernel
theorem cert08_ordinary07 : ordinaryGeometry ordinary04 rows08 counts08 7 = true := by decide +kernel
theorem cert08_vertex08 : vertexGeometry rows08 blocks08 8 = true := by decide +kernel
theorem cert08_ordinary08 : ordinaryGeometry ordinary04 rows08 counts08 8 = true := by decide +kernel
theorem cert08_vertex09 : vertexGeometry rows08 blocks08 9 = true := by decide +kernel
theorem cert08_ordinary09 : ordinaryGeometry ordinary04 rows08 counts08 9 = true := by decide +kernel
theorem cert08_vertex10 : vertexGeometry rows08 blocks08 10 = true := by decide +kernel
theorem cert08_ordinary10 : ordinaryGeometry ordinary04 rows08 counts08 10 = true := by decide +kernel
theorem cert08_vertex11 : vertexGeometry rows08 blocks08 11 = true := by decide +kernel
theorem cert08_ordinary11 : ordinaryGeometry ordinary04 rows08 counts08 11 = true := by decide +kernel
theorem cert08_vertex12 : vertexGeometry rows08 blocks08 12 = true := by decide +kernel
theorem cert08_ordinary12 : ordinaryGeometry ordinary04 rows08 counts08 12 = true := by decide +kernel
theorem cert08_vertex13 : vertexGeometry rows08 blocks08 13 = true := by decide +kernel
theorem cert08_ordinary13 : ordinaryGeometry ordinary04 rows08 counts08 13 = true := by decide +kernel
theorem cert08_vertex14 : vertexGeometry rows08 blocks08 14 = true := by decide +kernel
theorem cert08_ordinary14 : ordinaryGeometry ordinary04 rows08 counts08 14 = true := by decide +kernel
theorem cert08_vertex15 : vertexGeometry rows08 blocks08 15 = true := by decide +kernel
theorem cert08_ordinary15 : ordinaryGeometry ordinary04 rows08 counts08 15 = true := by decide +kernel
theorem cert08_vertex16 : vertexGeometry rows08 blocks08 16 = true := by decide +kernel
theorem cert08_ordinary16 : ordinaryGeometry ordinary04 rows08 counts08 16 = true := by decide +kernel
theorem cert08_vertex17 : vertexGeometry rows08 blocks08 17 = true := by decide +kernel
theorem cert08_ordinary17 : ordinaryGeometry ordinary04 rows08 counts08 17 = true := by decide +kernel

def verified08 : Prop :=
    dimensions ordinary04 rows08 blocks08 counts08 = true ∧
    vertexGeometry rows08 blocks08 0 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 0 = true ∧
    vertexGeometry rows08 blocks08 1 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 1 = true ∧
    vertexGeometry rows08 blocks08 2 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 2 = true ∧
    vertexGeometry rows08 blocks08 3 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 3 = true ∧
    vertexGeometry rows08 blocks08 4 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 4 = true ∧
    vertexGeometry rows08 blocks08 5 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 5 = true ∧
    vertexGeometry rows08 blocks08 6 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 6 = true ∧
    vertexGeometry rows08 blocks08 7 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 7 = true ∧
    vertexGeometry rows08 blocks08 8 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 8 = true ∧
    vertexGeometry rows08 blocks08 9 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 9 = true ∧
    vertexGeometry rows08 blocks08 10 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 10 = true ∧
    vertexGeometry rows08 blocks08 11 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 11 = true ∧
    vertexGeometry rows08 blocks08 12 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 12 = true ∧
    vertexGeometry rows08 blocks08 13 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 13 = true ∧
    vertexGeometry rows08 blocks08 14 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 14 = true ∧
    vertexGeometry rows08 blocks08 15 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 15 = true ∧
    vertexGeometry rows08 blocks08 16 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 16 = true ∧
    vertexGeometry rows08 blocks08 17 = true ∧
    ordinaryGeometry ordinary04 rows08 counts08 17 = true
theorem valid08 : verified08 :=
  ⟨cert08_dim, cert08_vertex00, cert08_ordinary00, cert08_vertex01, cert08_ordinary01, cert08_vertex02, cert08_ordinary02, cert08_vertex03, cert08_ordinary03, cert08_vertex04, cert08_ordinary04, cert08_vertex05, cert08_ordinary05, cert08_vertex06, cert08_ordinary06, cert08_vertex07, cert08_ordinary07, cert08_vertex08, cert08_ordinary08, cert08_vertex09, cert08_ordinary09, cert08_vertex10, cert08_ordinary10, cert08_vertex11, cert08_ordinary11, cert08_vertex12, cert08_ordinary12, cert08_vertex13, cert08_ordinary13, cert08_vertex14, cert08_ordinary14, cert08_vertex15, cert08_ordinary15, cert08_vertex16, cert08_ordinary16, cert08_vertex17, cert08_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid08
