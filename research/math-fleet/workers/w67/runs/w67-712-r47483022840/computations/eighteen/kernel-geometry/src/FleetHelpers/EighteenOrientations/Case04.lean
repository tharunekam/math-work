prelude
import FleetHelpers.EighteenOrientations.Model02
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows04 : Word := #[444, 36417, 232960, 101952, 101952, 101952, 29060, 318, 258048, 160128, 160128, 160128, 63, 63, 63, 225408, 3651, 123]
def blocks04 : Word := #[36417, 318, 225408]
def counts04 : Word := #[81, 75, 66, 61, 55, 49, 36, 15, 9, 17, 13, 9, 0, 0, 0, 0, 0, 0]
theorem cert04_dim : dimensions ordinary02 rows04 blocks04 counts04 = true := by decide +kernel
theorem cert04_vertex00 : vertexGeometry rows04 blocks04 0 = true := by decide +kernel
theorem cert04_ordinary00 : ordinaryGeometry ordinary02 rows04 counts04 0 = true := by decide +kernel
theorem cert04_vertex01 : vertexGeometry rows04 blocks04 1 = true := by decide +kernel
theorem cert04_ordinary01 : ordinaryGeometry ordinary02 rows04 counts04 1 = true := by decide +kernel
theorem cert04_vertex02 : vertexGeometry rows04 blocks04 2 = true := by decide +kernel
theorem cert04_ordinary02 : ordinaryGeometry ordinary02 rows04 counts04 2 = true := by decide +kernel
theorem cert04_vertex03 : vertexGeometry rows04 blocks04 3 = true := by decide +kernel
theorem cert04_ordinary03 : ordinaryGeometry ordinary02 rows04 counts04 3 = true := by decide +kernel
theorem cert04_vertex04 : vertexGeometry rows04 blocks04 4 = true := by decide +kernel
theorem cert04_ordinary04 : ordinaryGeometry ordinary02 rows04 counts04 4 = true := by decide +kernel
theorem cert04_vertex05 : vertexGeometry rows04 blocks04 5 = true := by decide +kernel
theorem cert04_ordinary05 : ordinaryGeometry ordinary02 rows04 counts04 5 = true := by decide +kernel
theorem cert04_vertex06 : vertexGeometry rows04 blocks04 6 = true := by decide +kernel
theorem cert04_ordinary06 : ordinaryGeometry ordinary02 rows04 counts04 6 = true := by decide +kernel
theorem cert04_vertex07 : vertexGeometry rows04 blocks04 7 = true := by decide +kernel
theorem cert04_ordinary07 : ordinaryGeometry ordinary02 rows04 counts04 7 = true := by decide +kernel
theorem cert04_vertex08 : vertexGeometry rows04 blocks04 8 = true := by decide +kernel
theorem cert04_ordinary08 : ordinaryGeometry ordinary02 rows04 counts04 8 = true := by decide +kernel
theorem cert04_vertex09 : vertexGeometry rows04 blocks04 9 = true := by decide +kernel
theorem cert04_ordinary09 : ordinaryGeometry ordinary02 rows04 counts04 9 = true := by decide +kernel
theorem cert04_vertex10 : vertexGeometry rows04 blocks04 10 = true := by decide +kernel
theorem cert04_ordinary10 : ordinaryGeometry ordinary02 rows04 counts04 10 = true := by decide +kernel
theorem cert04_vertex11 : vertexGeometry rows04 blocks04 11 = true := by decide +kernel
theorem cert04_ordinary11 : ordinaryGeometry ordinary02 rows04 counts04 11 = true := by decide +kernel
theorem cert04_vertex12 : vertexGeometry rows04 blocks04 12 = true := by decide +kernel
theorem cert04_ordinary12 : ordinaryGeometry ordinary02 rows04 counts04 12 = true := by decide +kernel
theorem cert04_vertex13 : vertexGeometry rows04 blocks04 13 = true := by decide +kernel
theorem cert04_ordinary13 : ordinaryGeometry ordinary02 rows04 counts04 13 = true := by decide +kernel
theorem cert04_vertex14 : vertexGeometry rows04 blocks04 14 = true := by decide +kernel
theorem cert04_ordinary14 : ordinaryGeometry ordinary02 rows04 counts04 14 = true := by decide +kernel
theorem cert04_vertex15 : vertexGeometry rows04 blocks04 15 = true := by decide +kernel
theorem cert04_ordinary15 : ordinaryGeometry ordinary02 rows04 counts04 15 = true := by decide +kernel
theorem cert04_vertex16 : vertexGeometry rows04 blocks04 16 = true := by decide +kernel
theorem cert04_ordinary16 : ordinaryGeometry ordinary02 rows04 counts04 16 = true := by decide +kernel
theorem cert04_vertex17 : vertexGeometry rows04 blocks04 17 = true := by decide +kernel
theorem cert04_ordinary17 : ordinaryGeometry ordinary02 rows04 counts04 17 = true := by decide +kernel

def verified04 : Prop :=
    dimensions ordinary02 rows04 blocks04 counts04 = true ∧
    vertexGeometry rows04 blocks04 0 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 0 = true ∧
    vertexGeometry rows04 blocks04 1 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 1 = true ∧
    vertexGeometry rows04 blocks04 2 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 2 = true ∧
    vertexGeometry rows04 blocks04 3 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 3 = true ∧
    vertexGeometry rows04 blocks04 4 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 4 = true ∧
    vertexGeometry rows04 blocks04 5 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 5 = true ∧
    vertexGeometry rows04 blocks04 6 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 6 = true ∧
    vertexGeometry rows04 blocks04 7 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 7 = true ∧
    vertexGeometry rows04 blocks04 8 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 8 = true ∧
    vertexGeometry rows04 blocks04 9 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 9 = true ∧
    vertexGeometry rows04 blocks04 10 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 10 = true ∧
    vertexGeometry rows04 blocks04 11 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 11 = true ∧
    vertexGeometry rows04 blocks04 12 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 12 = true ∧
    vertexGeometry rows04 blocks04 13 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 13 = true ∧
    vertexGeometry rows04 blocks04 14 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 14 = true ∧
    vertexGeometry rows04 blocks04 15 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 15 = true ∧
    vertexGeometry rows04 blocks04 16 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 16 = true ∧
    vertexGeometry rows04 blocks04 17 = true ∧
    ordinaryGeometry ordinary02 rows04 counts04 17 = true
theorem valid04 : verified04 :=
  ⟨cert04_dim, cert04_vertex00, cert04_ordinary00, cert04_vertex01, cert04_ordinary01, cert04_vertex02, cert04_ordinary02, cert04_vertex03, cert04_ordinary03, cert04_vertex04, cert04_ordinary04, cert04_vertex05, cert04_ordinary05, cert04_vertex06, cert04_ordinary06, cert04_vertex07, cert04_ordinary07, cert04_vertex08, cert04_ordinary08, cert04_vertex09, cert04_ordinary09, cert04_vertex10, cert04_ordinary10, cert04_vertex11, cert04_ordinary11, cert04_vertex12, cert04_ordinary12, cert04_vertex13, cert04_ordinary13, cert04_vertex14, cert04_ordinary14, cert04_vertex15, cert04_ordinary15, cert04_vertex16, cert04_ordinary16, cert04_vertex17, cert04_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid04
