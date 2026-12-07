prelude
import FleetHelpers.EighteenOrientations.Model10
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows20 : Word := #[64512, 64512, 64512, 64512, 3040, 196623, 196623, 196623, 196623, 163855, 1008, 193536, 1008, 1008, 1008, 66032, 32256, 65567]
def blocks20 : Word := #[65567, 3040, 193536]
def counts20 : Word := #[81, 75, 69, 63, 37, 35, 33, 31, 29, 22, 2, 2, 2, 2, 2, 1, 0, 0]
theorem cert20_dim : dimensions ordinary10 rows20 blocks20 counts20 = true := by decide +kernel
theorem cert20_vertex00 : vertexGeometry rows20 blocks20 0 = true := by decide +kernel
theorem cert20_ordinary00 : ordinaryGeometry ordinary10 rows20 counts20 0 = true := by decide +kernel
theorem cert20_vertex01 : vertexGeometry rows20 blocks20 1 = true := by decide +kernel
theorem cert20_ordinary01 : ordinaryGeometry ordinary10 rows20 counts20 1 = true := by decide +kernel
theorem cert20_vertex02 : vertexGeometry rows20 blocks20 2 = true := by decide +kernel
theorem cert20_ordinary02 : ordinaryGeometry ordinary10 rows20 counts20 2 = true := by decide +kernel
theorem cert20_vertex03 : vertexGeometry rows20 blocks20 3 = true := by decide +kernel
theorem cert20_ordinary03 : ordinaryGeometry ordinary10 rows20 counts20 3 = true := by decide +kernel
theorem cert20_vertex04 : vertexGeometry rows20 blocks20 4 = true := by decide +kernel
theorem cert20_ordinary04 : ordinaryGeometry ordinary10 rows20 counts20 4 = true := by decide +kernel
theorem cert20_vertex05 : vertexGeometry rows20 blocks20 5 = true := by decide +kernel
theorem cert20_ordinary05 : ordinaryGeometry ordinary10 rows20 counts20 5 = true := by decide +kernel
theorem cert20_vertex06 : vertexGeometry rows20 blocks20 6 = true := by decide +kernel
theorem cert20_ordinary06 : ordinaryGeometry ordinary10 rows20 counts20 6 = true := by decide +kernel
theorem cert20_vertex07 : vertexGeometry rows20 blocks20 7 = true := by decide +kernel
theorem cert20_ordinary07 : ordinaryGeometry ordinary10 rows20 counts20 7 = true := by decide +kernel
theorem cert20_vertex08 : vertexGeometry rows20 blocks20 8 = true := by decide +kernel
theorem cert20_ordinary08 : ordinaryGeometry ordinary10 rows20 counts20 8 = true := by decide +kernel
theorem cert20_vertex09 : vertexGeometry rows20 blocks20 9 = true := by decide +kernel
theorem cert20_ordinary09 : ordinaryGeometry ordinary10 rows20 counts20 9 = true := by decide +kernel
theorem cert20_vertex10 : vertexGeometry rows20 blocks20 10 = true := by decide +kernel
theorem cert20_ordinary10 : ordinaryGeometry ordinary10 rows20 counts20 10 = true := by decide +kernel
theorem cert20_vertex11 : vertexGeometry rows20 blocks20 11 = true := by decide +kernel
theorem cert20_ordinary11 : ordinaryGeometry ordinary10 rows20 counts20 11 = true := by decide +kernel
theorem cert20_vertex12 : vertexGeometry rows20 blocks20 12 = true := by decide +kernel
theorem cert20_ordinary12 : ordinaryGeometry ordinary10 rows20 counts20 12 = true := by decide +kernel
theorem cert20_vertex13 : vertexGeometry rows20 blocks20 13 = true := by decide +kernel
theorem cert20_ordinary13 : ordinaryGeometry ordinary10 rows20 counts20 13 = true := by decide +kernel
theorem cert20_vertex14 : vertexGeometry rows20 blocks20 14 = true := by decide +kernel
theorem cert20_ordinary14 : ordinaryGeometry ordinary10 rows20 counts20 14 = true := by decide +kernel
theorem cert20_vertex15 : vertexGeometry rows20 blocks20 15 = true := by decide +kernel
theorem cert20_ordinary15 : ordinaryGeometry ordinary10 rows20 counts20 15 = true := by decide +kernel
theorem cert20_vertex16 : vertexGeometry rows20 blocks20 16 = true := by decide +kernel
theorem cert20_ordinary16 : ordinaryGeometry ordinary10 rows20 counts20 16 = true := by decide +kernel
theorem cert20_vertex17 : vertexGeometry rows20 blocks20 17 = true := by decide +kernel
theorem cert20_ordinary17 : ordinaryGeometry ordinary10 rows20 counts20 17 = true := by decide +kernel

def verified20 : Prop :=
    dimensions ordinary10 rows20 blocks20 counts20 = true ∧
    vertexGeometry rows20 blocks20 0 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 0 = true ∧
    vertexGeometry rows20 blocks20 1 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 1 = true ∧
    vertexGeometry rows20 blocks20 2 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 2 = true ∧
    vertexGeometry rows20 blocks20 3 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 3 = true ∧
    vertexGeometry rows20 blocks20 4 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 4 = true ∧
    vertexGeometry rows20 blocks20 5 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 5 = true ∧
    vertexGeometry rows20 blocks20 6 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 6 = true ∧
    vertexGeometry rows20 blocks20 7 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 7 = true ∧
    vertexGeometry rows20 blocks20 8 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 8 = true ∧
    vertexGeometry rows20 blocks20 9 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 9 = true ∧
    vertexGeometry rows20 blocks20 10 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 10 = true ∧
    vertexGeometry rows20 blocks20 11 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 11 = true ∧
    vertexGeometry rows20 blocks20 12 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 12 = true ∧
    vertexGeometry rows20 blocks20 13 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 13 = true ∧
    vertexGeometry rows20 blocks20 14 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 14 = true ∧
    vertexGeometry rows20 blocks20 15 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 15 = true ∧
    vertexGeometry rows20 blocks20 16 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 16 = true ∧
    vertexGeometry rows20 blocks20 17 = true ∧
    ordinaryGeometry ordinary10 rows20 counts20 17 = true
theorem valid20 : verified20 :=
  ⟨cert20_dim, cert20_vertex00, cert20_ordinary00, cert20_vertex01, cert20_ordinary01, cert20_vertex02, cert20_ordinary02, cert20_vertex03, cert20_ordinary03, cert20_vertex04, cert20_ordinary04, cert20_vertex05, cert20_ordinary05, cert20_vertex06, cert20_ordinary06, cert20_vertex07, cert20_ordinary07, cert20_vertex08, cert20_ordinary08, cert20_vertex09, cert20_ordinary09, cert20_vertex10, cert20_ordinary10, cert20_vertex11, cert20_ordinary11, cert20_vertex12, cert20_ordinary12, cert20_vertex13, cert20_ordinary13, cert20_vertex14, cert20_ordinary14, cert20_vertex15, cert20_ordinary15, cert20_vertex16, cert20_ordinary16, cert20_vertex17, cert20_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid20
