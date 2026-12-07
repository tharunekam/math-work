prelude
import FleetHelpers.EighteenOrientations.Model15
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows30 : Word := #[252, 252, 116480, 116480, 116480, 14364, 34720, 14364, 145411, 145411, 145411, 12380, 245763, 245763, 2016, 215043, 2016, 252]
def blocks30 : Word := #[215043, 12380, 34720]
def counts30 : Word := #[81, 75, 60, 54, 48, 36, 33, 30, 23, 19, 15, 8, 4, 0, 0, 0, 0, 0]
theorem cert30_dim : dimensions ordinary15 rows30 blocks30 counts30 = true := by decide +kernel
theorem cert30_vertex00 : vertexGeometry rows30 blocks30 0 = true := by decide +kernel
theorem cert30_ordinary00 : ordinaryGeometry ordinary15 rows30 counts30 0 = true := by decide +kernel
theorem cert30_vertex01 : vertexGeometry rows30 blocks30 1 = true := by decide +kernel
theorem cert30_ordinary01 : ordinaryGeometry ordinary15 rows30 counts30 1 = true := by decide +kernel
theorem cert30_vertex02 : vertexGeometry rows30 blocks30 2 = true := by decide +kernel
theorem cert30_ordinary02 : ordinaryGeometry ordinary15 rows30 counts30 2 = true := by decide +kernel
theorem cert30_vertex03 : vertexGeometry rows30 blocks30 3 = true := by decide +kernel
theorem cert30_ordinary03 : ordinaryGeometry ordinary15 rows30 counts30 3 = true := by decide +kernel
theorem cert30_vertex04 : vertexGeometry rows30 blocks30 4 = true := by decide +kernel
theorem cert30_ordinary04 : ordinaryGeometry ordinary15 rows30 counts30 4 = true := by decide +kernel
theorem cert30_vertex05 : vertexGeometry rows30 blocks30 5 = true := by decide +kernel
theorem cert30_ordinary05 : ordinaryGeometry ordinary15 rows30 counts30 5 = true := by decide +kernel
theorem cert30_vertex06 : vertexGeometry rows30 blocks30 6 = true := by decide +kernel
theorem cert30_ordinary06 : ordinaryGeometry ordinary15 rows30 counts30 6 = true := by decide +kernel
theorem cert30_vertex07 : vertexGeometry rows30 blocks30 7 = true := by decide +kernel
theorem cert30_ordinary07 : ordinaryGeometry ordinary15 rows30 counts30 7 = true := by decide +kernel
theorem cert30_vertex08 : vertexGeometry rows30 blocks30 8 = true := by decide +kernel
theorem cert30_ordinary08 : ordinaryGeometry ordinary15 rows30 counts30 8 = true := by decide +kernel
theorem cert30_vertex09 : vertexGeometry rows30 blocks30 9 = true := by decide +kernel
theorem cert30_ordinary09 : ordinaryGeometry ordinary15 rows30 counts30 9 = true := by decide +kernel
theorem cert30_vertex10 : vertexGeometry rows30 blocks30 10 = true := by decide +kernel
theorem cert30_ordinary10 : ordinaryGeometry ordinary15 rows30 counts30 10 = true := by decide +kernel
theorem cert30_vertex11 : vertexGeometry rows30 blocks30 11 = true := by decide +kernel
theorem cert30_ordinary11 : ordinaryGeometry ordinary15 rows30 counts30 11 = true := by decide +kernel
theorem cert30_vertex12 : vertexGeometry rows30 blocks30 12 = true := by decide +kernel
theorem cert30_ordinary12 : ordinaryGeometry ordinary15 rows30 counts30 12 = true := by decide +kernel
theorem cert30_vertex13 : vertexGeometry rows30 blocks30 13 = true := by decide +kernel
theorem cert30_ordinary13 : ordinaryGeometry ordinary15 rows30 counts30 13 = true := by decide +kernel
theorem cert30_vertex14 : vertexGeometry rows30 blocks30 14 = true := by decide +kernel
theorem cert30_ordinary14 : ordinaryGeometry ordinary15 rows30 counts30 14 = true := by decide +kernel
theorem cert30_vertex15 : vertexGeometry rows30 blocks30 15 = true := by decide +kernel
theorem cert30_ordinary15 : ordinaryGeometry ordinary15 rows30 counts30 15 = true := by decide +kernel
theorem cert30_vertex16 : vertexGeometry rows30 blocks30 16 = true := by decide +kernel
theorem cert30_ordinary16 : ordinaryGeometry ordinary15 rows30 counts30 16 = true := by decide +kernel
theorem cert30_vertex17 : vertexGeometry rows30 blocks30 17 = true := by decide +kernel
theorem cert30_ordinary17 : ordinaryGeometry ordinary15 rows30 counts30 17 = true := by decide +kernel

def verified30 : Prop :=
    dimensions ordinary15 rows30 blocks30 counts30 = true ∧
    vertexGeometry rows30 blocks30 0 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 0 = true ∧
    vertexGeometry rows30 blocks30 1 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 1 = true ∧
    vertexGeometry rows30 blocks30 2 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 2 = true ∧
    vertexGeometry rows30 blocks30 3 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 3 = true ∧
    vertexGeometry rows30 blocks30 4 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 4 = true ∧
    vertexGeometry rows30 blocks30 5 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 5 = true ∧
    vertexGeometry rows30 blocks30 6 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 6 = true ∧
    vertexGeometry rows30 blocks30 7 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 7 = true ∧
    vertexGeometry rows30 blocks30 8 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 8 = true ∧
    vertexGeometry rows30 blocks30 9 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 9 = true ∧
    vertexGeometry rows30 blocks30 10 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 10 = true ∧
    vertexGeometry rows30 blocks30 11 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 11 = true ∧
    vertexGeometry rows30 blocks30 12 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 12 = true ∧
    vertexGeometry rows30 blocks30 13 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 13 = true ∧
    vertexGeometry rows30 blocks30 14 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 14 = true ∧
    vertexGeometry rows30 blocks30 15 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 15 = true ∧
    vertexGeometry rows30 blocks30 16 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 16 = true ∧
    vertexGeometry rows30 blocks30 17 = true ∧
    ordinaryGeometry ordinary15 rows30 counts30 17 = true
theorem valid30 : verified30 :=
  ⟨cert30_dim, cert30_vertex00, cert30_ordinary00, cert30_vertex01, cert30_ordinary01, cert30_vertex02, cert30_ordinary02, cert30_vertex03, cert30_ordinary03, cert30_vertex04, cert30_ordinary04, cert30_vertex05, cert30_ordinary05, cert30_vertex06, cert30_ordinary06, cert30_vertex07, cert30_ordinary07, cert30_vertex08, cert30_ordinary08, cert30_vertex09, cert30_ordinary09, cert30_vertex10, cert30_ordinary10, cert30_vertex11, cert30_ordinary11, cert30_vertex12, cert30_ordinary12, cert30_vertex13, cert30_ordinary13, cert30_vertex14, cert30_ordinary14, cert30_vertex15, cert30_ordinary15, cert30_vertex16, cert30_ordinary16, cert30_vertex17, cert30_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid30
