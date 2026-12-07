prelude
import FleetHelpers.EighteenOrientations.Model14
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows29 : Word := #[2016, 2016, 2016, 2016, 2016, 129024, 129024, 129024, 129024, 129024, 129024, 131103, 131103, 131103, 131103, 131103, 131103, 2016]
def blocks29 : Word := #[131103, 2016, 129024]
def counts29 : Word := #[81, 75, 69, 63, 57, 36, 30, 24, 18, 12, 6, 5, 4, 3, 2, 1, 0, 0]
theorem cert29_dim : dimensions ordinary14 rows29 blocks29 counts29 = true := by decide +kernel
theorem cert29_vertex00 : vertexGeometry rows29 blocks29 0 = true := by decide +kernel
theorem cert29_ordinary00 : ordinaryGeometry ordinary14 rows29 counts29 0 = true := by decide +kernel
theorem cert29_vertex01 : vertexGeometry rows29 blocks29 1 = true := by decide +kernel
theorem cert29_ordinary01 : ordinaryGeometry ordinary14 rows29 counts29 1 = true := by decide +kernel
theorem cert29_vertex02 : vertexGeometry rows29 blocks29 2 = true := by decide +kernel
theorem cert29_ordinary02 : ordinaryGeometry ordinary14 rows29 counts29 2 = true := by decide +kernel
theorem cert29_vertex03 : vertexGeometry rows29 blocks29 3 = true := by decide +kernel
theorem cert29_ordinary03 : ordinaryGeometry ordinary14 rows29 counts29 3 = true := by decide +kernel
theorem cert29_vertex04 : vertexGeometry rows29 blocks29 4 = true := by decide +kernel
theorem cert29_ordinary04 : ordinaryGeometry ordinary14 rows29 counts29 4 = true := by decide +kernel
theorem cert29_vertex05 : vertexGeometry rows29 blocks29 5 = true := by decide +kernel
theorem cert29_ordinary05 : ordinaryGeometry ordinary14 rows29 counts29 5 = true := by decide +kernel
theorem cert29_vertex06 : vertexGeometry rows29 blocks29 6 = true := by decide +kernel
theorem cert29_ordinary06 : ordinaryGeometry ordinary14 rows29 counts29 6 = true := by decide +kernel
theorem cert29_vertex07 : vertexGeometry rows29 blocks29 7 = true := by decide +kernel
theorem cert29_ordinary07 : ordinaryGeometry ordinary14 rows29 counts29 7 = true := by decide +kernel
theorem cert29_vertex08 : vertexGeometry rows29 blocks29 8 = true := by decide +kernel
theorem cert29_ordinary08 : ordinaryGeometry ordinary14 rows29 counts29 8 = true := by decide +kernel
theorem cert29_vertex09 : vertexGeometry rows29 blocks29 9 = true := by decide +kernel
theorem cert29_ordinary09 : ordinaryGeometry ordinary14 rows29 counts29 9 = true := by decide +kernel
theorem cert29_vertex10 : vertexGeometry rows29 blocks29 10 = true := by decide +kernel
theorem cert29_ordinary10 : ordinaryGeometry ordinary14 rows29 counts29 10 = true := by decide +kernel
theorem cert29_vertex11 : vertexGeometry rows29 blocks29 11 = true := by decide +kernel
theorem cert29_ordinary11 : ordinaryGeometry ordinary14 rows29 counts29 11 = true := by decide +kernel
theorem cert29_vertex12 : vertexGeometry rows29 blocks29 12 = true := by decide +kernel
theorem cert29_ordinary12 : ordinaryGeometry ordinary14 rows29 counts29 12 = true := by decide +kernel
theorem cert29_vertex13 : vertexGeometry rows29 blocks29 13 = true := by decide +kernel
theorem cert29_ordinary13 : ordinaryGeometry ordinary14 rows29 counts29 13 = true := by decide +kernel
theorem cert29_vertex14 : vertexGeometry rows29 blocks29 14 = true := by decide +kernel
theorem cert29_ordinary14 : ordinaryGeometry ordinary14 rows29 counts29 14 = true := by decide +kernel
theorem cert29_vertex15 : vertexGeometry rows29 blocks29 15 = true := by decide +kernel
theorem cert29_ordinary15 : ordinaryGeometry ordinary14 rows29 counts29 15 = true := by decide +kernel
theorem cert29_vertex16 : vertexGeometry rows29 blocks29 16 = true := by decide +kernel
theorem cert29_ordinary16 : ordinaryGeometry ordinary14 rows29 counts29 16 = true := by decide +kernel
theorem cert29_vertex17 : vertexGeometry rows29 blocks29 17 = true := by decide +kernel
theorem cert29_ordinary17 : ordinaryGeometry ordinary14 rows29 counts29 17 = true := by decide +kernel

def verified29 : Prop :=
    dimensions ordinary14 rows29 blocks29 counts29 = true ∧
    vertexGeometry rows29 blocks29 0 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 0 = true ∧
    vertexGeometry rows29 blocks29 1 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 1 = true ∧
    vertexGeometry rows29 blocks29 2 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 2 = true ∧
    vertexGeometry rows29 blocks29 3 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 3 = true ∧
    vertexGeometry rows29 blocks29 4 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 4 = true ∧
    vertexGeometry rows29 blocks29 5 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 5 = true ∧
    vertexGeometry rows29 blocks29 6 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 6 = true ∧
    vertexGeometry rows29 blocks29 7 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 7 = true ∧
    vertexGeometry rows29 blocks29 8 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 8 = true ∧
    vertexGeometry rows29 blocks29 9 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 9 = true ∧
    vertexGeometry rows29 blocks29 10 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 10 = true ∧
    vertexGeometry rows29 blocks29 11 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 11 = true ∧
    vertexGeometry rows29 blocks29 12 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 12 = true ∧
    vertexGeometry rows29 blocks29 13 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 13 = true ∧
    vertexGeometry rows29 blocks29 14 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 14 = true ∧
    vertexGeometry rows29 blocks29 15 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 15 = true ∧
    vertexGeometry rows29 blocks29 16 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 16 = true ∧
    vertexGeometry rows29 blocks29 17 = true ∧
    ordinaryGeometry ordinary14 rows29 counts29 17 = true
theorem valid29 : verified29 :=
  ⟨cert29_dim, cert29_vertex00, cert29_ordinary00, cert29_vertex01, cert29_ordinary01, cert29_vertex02, cert29_ordinary02, cert29_vertex03, cert29_ordinary03, cert29_vertex04, cert29_ordinary04, cert29_vertex05, cert29_ordinary05, cert29_vertex06, cert29_ordinary06, cert29_vertex07, cert29_ordinary07, cert29_vertex08, cert29_ordinary08, cert29_vertex09, cert29_ordinary09, cert29_vertex10, cert29_ordinary10, cert29_vertex11, cert29_ordinary11, cert29_vertex12, cert29_ordinary12, cert29_vertex13, cert29_ordinary13, cert29_vertex14, cert29_ordinary14, cert29_vertex15, cert29_ordinary15, cert29_vertex16, cert29_ordinary16, cert29_vertex17, cert29_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid29
