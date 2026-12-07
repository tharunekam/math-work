prelude
import FleetHelpers.EighteenOrientations.Model00
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows00 : Word := #[69504, 253953, 253953, 253953, 366, 192513, 200193, 126, 200320, 4158, 4158, 4158, 462, 4032, 4032, 4032, 61488, 61457]
def blocks00 : Word := #[61457, 366, 200320]
def counts00 : Word := #[81, 70, 65, 60, 52, 47, 28, 17, 17, 16, 15, 14, 1, 1, 1, 1, 0, 0]
theorem cert00_dim : dimensions ordinary00 rows00 blocks00 counts00 = true := by decide +kernel
theorem cert00_vertex00 : vertexGeometry rows00 blocks00 0 = true := by decide +kernel
theorem cert00_ordinary00 : ordinaryGeometry ordinary00 rows00 counts00 0 = true := by decide +kernel
theorem cert00_vertex01 : vertexGeometry rows00 blocks00 1 = true := by decide +kernel
theorem cert00_ordinary01 : ordinaryGeometry ordinary00 rows00 counts00 1 = true := by decide +kernel
theorem cert00_vertex02 : vertexGeometry rows00 blocks00 2 = true := by decide +kernel
theorem cert00_ordinary02 : ordinaryGeometry ordinary00 rows00 counts00 2 = true := by decide +kernel
theorem cert00_vertex03 : vertexGeometry rows00 blocks00 3 = true := by decide +kernel
theorem cert00_ordinary03 : ordinaryGeometry ordinary00 rows00 counts00 3 = true := by decide +kernel
theorem cert00_vertex04 : vertexGeometry rows00 blocks00 4 = true := by decide +kernel
theorem cert00_ordinary04 : ordinaryGeometry ordinary00 rows00 counts00 4 = true := by decide +kernel
theorem cert00_vertex05 : vertexGeometry rows00 blocks00 5 = true := by decide +kernel
theorem cert00_ordinary05 : ordinaryGeometry ordinary00 rows00 counts00 5 = true := by decide +kernel
theorem cert00_vertex06 : vertexGeometry rows00 blocks00 6 = true := by decide +kernel
theorem cert00_ordinary06 : ordinaryGeometry ordinary00 rows00 counts00 6 = true := by decide +kernel
theorem cert00_vertex07 : vertexGeometry rows00 blocks00 7 = true := by decide +kernel
theorem cert00_ordinary07 : ordinaryGeometry ordinary00 rows00 counts00 7 = true := by decide +kernel
theorem cert00_vertex08 : vertexGeometry rows00 blocks00 8 = true := by decide +kernel
theorem cert00_ordinary08 : ordinaryGeometry ordinary00 rows00 counts00 8 = true := by decide +kernel
theorem cert00_vertex09 : vertexGeometry rows00 blocks00 9 = true := by decide +kernel
theorem cert00_ordinary09 : ordinaryGeometry ordinary00 rows00 counts00 9 = true := by decide +kernel
theorem cert00_vertex10 : vertexGeometry rows00 blocks00 10 = true := by decide +kernel
theorem cert00_ordinary10 : ordinaryGeometry ordinary00 rows00 counts00 10 = true := by decide +kernel
theorem cert00_vertex11 : vertexGeometry rows00 blocks00 11 = true := by decide +kernel
theorem cert00_ordinary11 : ordinaryGeometry ordinary00 rows00 counts00 11 = true := by decide +kernel
theorem cert00_vertex12 : vertexGeometry rows00 blocks00 12 = true := by decide +kernel
theorem cert00_ordinary12 : ordinaryGeometry ordinary00 rows00 counts00 12 = true := by decide +kernel
theorem cert00_vertex13 : vertexGeometry rows00 blocks00 13 = true := by decide +kernel
theorem cert00_ordinary13 : ordinaryGeometry ordinary00 rows00 counts00 13 = true := by decide +kernel
theorem cert00_vertex14 : vertexGeometry rows00 blocks00 14 = true := by decide +kernel
theorem cert00_ordinary14 : ordinaryGeometry ordinary00 rows00 counts00 14 = true := by decide +kernel
theorem cert00_vertex15 : vertexGeometry rows00 blocks00 15 = true := by decide +kernel
theorem cert00_ordinary15 : ordinaryGeometry ordinary00 rows00 counts00 15 = true := by decide +kernel
theorem cert00_vertex16 : vertexGeometry rows00 blocks00 16 = true := by decide +kernel
theorem cert00_ordinary16 : ordinaryGeometry ordinary00 rows00 counts00 16 = true := by decide +kernel
theorem cert00_vertex17 : vertexGeometry rows00 blocks00 17 = true := by decide +kernel
theorem cert00_ordinary17 : ordinaryGeometry ordinary00 rows00 counts00 17 = true := by decide +kernel

def verified00 : Prop :=
    dimensions ordinary00 rows00 blocks00 counts00 = true ∧
    vertexGeometry rows00 blocks00 0 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 0 = true ∧
    vertexGeometry rows00 blocks00 1 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 1 = true ∧
    vertexGeometry rows00 blocks00 2 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 2 = true ∧
    vertexGeometry rows00 blocks00 3 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 3 = true ∧
    vertexGeometry rows00 blocks00 4 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 4 = true ∧
    vertexGeometry rows00 blocks00 5 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 5 = true ∧
    vertexGeometry rows00 blocks00 6 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 6 = true ∧
    vertexGeometry rows00 blocks00 7 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 7 = true ∧
    vertexGeometry rows00 blocks00 8 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 8 = true ∧
    vertexGeometry rows00 blocks00 9 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 9 = true ∧
    vertexGeometry rows00 blocks00 10 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 10 = true ∧
    vertexGeometry rows00 blocks00 11 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 11 = true ∧
    vertexGeometry rows00 blocks00 12 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 12 = true ∧
    vertexGeometry rows00 blocks00 13 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 13 = true ∧
    vertexGeometry rows00 blocks00 14 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 14 = true ∧
    vertexGeometry rows00 blocks00 15 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 15 = true ∧
    vertexGeometry rows00 blocks00 16 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 16 = true ∧
    vertexGeometry rows00 blocks00 17 = true ∧
    ordinaryGeometry ordinary00 rows00 counts00 17 = true
theorem valid00 : verified00 :=
  ⟨cert00_dim, cert00_vertex00, cert00_ordinary00, cert00_vertex01, cert00_ordinary01, cert00_vertex02, cert00_ordinary02, cert00_vertex03, cert00_ordinary03, cert00_vertex04, cert00_ordinary04, cert00_vertex05, cert00_ordinary05, cert00_vertex06, cert00_ordinary06, cert00_vertex07, cert00_ordinary07, cert00_vertex08, cert00_ordinary08, cert00_vertex09, cert00_ordinary09, cert00_vertex10, cert00_ordinary10, cert00_vertex11, cert00_ordinary11, cert00_vertex12, cert00_ordinary12, cert00_vertex13, cert00_ordinary13, cert00_vertex14, cert00_ordinary14, cert00_vertex15, cert00_ordinary15, cert00_vertex16, cert00_ordinary16, cert00_vertex17, cert00_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid00
