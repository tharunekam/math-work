prelude
import FleetHelpers.EighteenOrientations.Model03
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows06 : Word := #[103938, 158080, 99906, 99906, 2445, 34386, 27009, 2349, 258048, 160128, 160128, 235008, 126, 2109, 2109, 225408, 1650, 125]
def blocks06 : Word := #[2349, 34386, 225408]
def counts06 : Word := #[81, 70, 65, 60, 53, 50, 40, 19, 13, 15, 11, 9, 0, 0, 0, 0, 0, 0]
theorem cert06_dim : dimensions ordinary03 rows06 blocks06 counts06 = true := by decide +kernel
theorem cert06_vertex00 : vertexGeometry rows06 blocks06 0 = true := by decide +kernel
theorem cert06_ordinary00 : ordinaryGeometry ordinary03 rows06 counts06 0 = true := by decide +kernel
theorem cert06_vertex01 : vertexGeometry rows06 blocks06 1 = true := by decide +kernel
theorem cert06_ordinary01 : ordinaryGeometry ordinary03 rows06 counts06 1 = true := by decide +kernel
theorem cert06_vertex02 : vertexGeometry rows06 blocks06 2 = true := by decide +kernel
theorem cert06_ordinary02 : ordinaryGeometry ordinary03 rows06 counts06 2 = true := by decide +kernel
theorem cert06_vertex03 : vertexGeometry rows06 blocks06 3 = true := by decide +kernel
theorem cert06_ordinary03 : ordinaryGeometry ordinary03 rows06 counts06 3 = true := by decide +kernel
theorem cert06_vertex04 : vertexGeometry rows06 blocks06 4 = true := by decide +kernel
theorem cert06_ordinary04 : ordinaryGeometry ordinary03 rows06 counts06 4 = true := by decide +kernel
theorem cert06_vertex05 : vertexGeometry rows06 blocks06 5 = true := by decide +kernel
theorem cert06_ordinary05 : ordinaryGeometry ordinary03 rows06 counts06 5 = true := by decide +kernel
theorem cert06_vertex06 : vertexGeometry rows06 blocks06 6 = true := by decide +kernel
theorem cert06_ordinary06 : ordinaryGeometry ordinary03 rows06 counts06 6 = true := by decide +kernel
theorem cert06_vertex07 : vertexGeometry rows06 blocks06 7 = true := by decide +kernel
theorem cert06_ordinary07 : ordinaryGeometry ordinary03 rows06 counts06 7 = true := by decide +kernel
theorem cert06_vertex08 : vertexGeometry rows06 blocks06 8 = true := by decide +kernel
theorem cert06_ordinary08 : ordinaryGeometry ordinary03 rows06 counts06 8 = true := by decide +kernel
theorem cert06_vertex09 : vertexGeometry rows06 blocks06 9 = true := by decide +kernel
theorem cert06_ordinary09 : ordinaryGeometry ordinary03 rows06 counts06 9 = true := by decide +kernel
theorem cert06_vertex10 : vertexGeometry rows06 blocks06 10 = true := by decide +kernel
theorem cert06_ordinary10 : ordinaryGeometry ordinary03 rows06 counts06 10 = true := by decide +kernel
theorem cert06_vertex11 : vertexGeometry rows06 blocks06 11 = true := by decide +kernel
theorem cert06_ordinary11 : ordinaryGeometry ordinary03 rows06 counts06 11 = true := by decide +kernel
theorem cert06_vertex12 : vertexGeometry rows06 blocks06 12 = true := by decide +kernel
theorem cert06_ordinary12 : ordinaryGeometry ordinary03 rows06 counts06 12 = true := by decide +kernel
theorem cert06_vertex13 : vertexGeometry rows06 blocks06 13 = true := by decide +kernel
theorem cert06_ordinary13 : ordinaryGeometry ordinary03 rows06 counts06 13 = true := by decide +kernel
theorem cert06_vertex14 : vertexGeometry rows06 blocks06 14 = true := by decide +kernel
theorem cert06_ordinary14 : ordinaryGeometry ordinary03 rows06 counts06 14 = true := by decide +kernel
theorem cert06_vertex15 : vertexGeometry rows06 blocks06 15 = true := by decide +kernel
theorem cert06_ordinary15 : ordinaryGeometry ordinary03 rows06 counts06 15 = true := by decide +kernel
theorem cert06_vertex16 : vertexGeometry rows06 blocks06 16 = true := by decide +kernel
theorem cert06_ordinary16 : ordinaryGeometry ordinary03 rows06 counts06 16 = true := by decide +kernel
theorem cert06_vertex17 : vertexGeometry rows06 blocks06 17 = true := by decide +kernel
theorem cert06_ordinary17 : ordinaryGeometry ordinary03 rows06 counts06 17 = true := by decide +kernel

def verified06 : Prop :=
    dimensions ordinary03 rows06 blocks06 counts06 = true ∧
    vertexGeometry rows06 blocks06 0 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 0 = true ∧
    vertexGeometry rows06 blocks06 1 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 1 = true ∧
    vertexGeometry rows06 blocks06 2 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 2 = true ∧
    vertexGeometry rows06 blocks06 3 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 3 = true ∧
    vertexGeometry rows06 blocks06 4 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 4 = true ∧
    vertexGeometry rows06 blocks06 5 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 5 = true ∧
    vertexGeometry rows06 blocks06 6 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 6 = true ∧
    vertexGeometry rows06 blocks06 7 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 7 = true ∧
    vertexGeometry rows06 blocks06 8 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 8 = true ∧
    vertexGeometry rows06 blocks06 9 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 9 = true ∧
    vertexGeometry rows06 blocks06 10 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 10 = true ∧
    vertexGeometry rows06 blocks06 11 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 11 = true ∧
    vertexGeometry rows06 blocks06 12 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 12 = true ∧
    vertexGeometry rows06 blocks06 13 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 13 = true ∧
    vertexGeometry rows06 blocks06 14 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 14 = true ∧
    vertexGeometry rows06 blocks06 15 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 15 = true ∧
    vertexGeometry rows06 blocks06 16 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 16 = true ∧
    vertexGeometry rows06 blocks06 17 = true ∧
    ordinaryGeometry ordinary03 rows06 counts06 17 = true
theorem valid06 : verified06 :=
  ⟨cert06_dim, cert06_vertex00, cert06_ordinary00, cert06_vertex01, cert06_ordinary01, cert06_vertex02, cert06_ordinary02, cert06_vertex03, cert06_ordinary03, cert06_vertex04, cert06_ordinary04, cert06_vertex05, cert06_ordinary05, cert06_vertex06, cert06_ordinary06, cert06_vertex07, cert06_ordinary07, cert06_vertex08, cert06_ordinary08, cert06_vertex09, cert06_ordinary09, cert06_vertex10, cert06_ordinary10, cert06_vertex11, cert06_ordinary11, cert06_vertex12, cert06_ordinary12, cert06_vertex13, cert06_ordinary13, cert06_vertex14, cert06_ordinary14, cert06_vertex15, cert06_ordinary15, cert06_vertex16, cert06_ordinary16, cert06_vertex17, cert06_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid06
