prelude
import FleetHelpers.EighteenOrientations.Model03
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows07 : Word := #[103938, 158080, 99906, 99906, 2445, 2445, 27009, 258048, 258048, 160128, 160128, 235008, 126, 2109, 2109, 1650, 1650, 125]
def blocks07 : Word := #[2445, 1650, 258048]
def counts07 : Word := #[81, 70, 65, 60, 53, 50, 40, 19, 13, 15, 11, 9, 0, 0, 0, 0, 0, 0]
theorem cert07_dim : dimensions ordinary03 rows07 blocks07 counts07 = true := by decide +kernel
theorem cert07_vertex00 : vertexGeometry rows07 blocks07 0 = true := by decide +kernel
theorem cert07_ordinary00 : ordinaryGeometry ordinary03 rows07 counts07 0 = true := by decide +kernel
theorem cert07_vertex01 : vertexGeometry rows07 blocks07 1 = true := by decide +kernel
theorem cert07_ordinary01 : ordinaryGeometry ordinary03 rows07 counts07 1 = true := by decide +kernel
theorem cert07_vertex02 : vertexGeometry rows07 blocks07 2 = true := by decide +kernel
theorem cert07_ordinary02 : ordinaryGeometry ordinary03 rows07 counts07 2 = true := by decide +kernel
theorem cert07_vertex03 : vertexGeometry rows07 blocks07 3 = true := by decide +kernel
theorem cert07_ordinary03 : ordinaryGeometry ordinary03 rows07 counts07 3 = true := by decide +kernel
theorem cert07_vertex04 : vertexGeometry rows07 blocks07 4 = true := by decide +kernel
theorem cert07_ordinary04 : ordinaryGeometry ordinary03 rows07 counts07 4 = true := by decide +kernel
theorem cert07_vertex05 : vertexGeometry rows07 blocks07 5 = true := by decide +kernel
theorem cert07_ordinary05 : ordinaryGeometry ordinary03 rows07 counts07 5 = true := by decide +kernel
theorem cert07_vertex06 : vertexGeometry rows07 blocks07 6 = true := by decide +kernel
theorem cert07_ordinary06 : ordinaryGeometry ordinary03 rows07 counts07 6 = true := by decide +kernel
theorem cert07_vertex07 : vertexGeometry rows07 blocks07 7 = true := by decide +kernel
theorem cert07_ordinary07 : ordinaryGeometry ordinary03 rows07 counts07 7 = true := by decide +kernel
theorem cert07_vertex08 : vertexGeometry rows07 blocks07 8 = true := by decide +kernel
theorem cert07_ordinary08 : ordinaryGeometry ordinary03 rows07 counts07 8 = true := by decide +kernel
theorem cert07_vertex09 : vertexGeometry rows07 blocks07 9 = true := by decide +kernel
theorem cert07_ordinary09 : ordinaryGeometry ordinary03 rows07 counts07 9 = true := by decide +kernel
theorem cert07_vertex10 : vertexGeometry rows07 blocks07 10 = true := by decide +kernel
theorem cert07_ordinary10 : ordinaryGeometry ordinary03 rows07 counts07 10 = true := by decide +kernel
theorem cert07_vertex11 : vertexGeometry rows07 blocks07 11 = true := by decide +kernel
theorem cert07_ordinary11 : ordinaryGeometry ordinary03 rows07 counts07 11 = true := by decide +kernel
theorem cert07_vertex12 : vertexGeometry rows07 blocks07 12 = true := by decide +kernel
theorem cert07_ordinary12 : ordinaryGeometry ordinary03 rows07 counts07 12 = true := by decide +kernel
theorem cert07_vertex13 : vertexGeometry rows07 blocks07 13 = true := by decide +kernel
theorem cert07_ordinary13 : ordinaryGeometry ordinary03 rows07 counts07 13 = true := by decide +kernel
theorem cert07_vertex14 : vertexGeometry rows07 blocks07 14 = true := by decide +kernel
theorem cert07_ordinary14 : ordinaryGeometry ordinary03 rows07 counts07 14 = true := by decide +kernel
theorem cert07_vertex15 : vertexGeometry rows07 blocks07 15 = true := by decide +kernel
theorem cert07_ordinary15 : ordinaryGeometry ordinary03 rows07 counts07 15 = true := by decide +kernel
theorem cert07_vertex16 : vertexGeometry rows07 blocks07 16 = true := by decide +kernel
theorem cert07_ordinary16 : ordinaryGeometry ordinary03 rows07 counts07 16 = true := by decide +kernel
theorem cert07_vertex17 : vertexGeometry rows07 blocks07 17 = true := by decide +kernel
theorem cert07_ordinary17 : ordinaryGeometry ordinary03 rows07 counts07 17 = true := by decide +kernel

def verified07 : Prop :=
    dimensions ordinary03 rows07 blocks07 counts07 = true ∧
    vertexGeometry rows07 blocks07 0 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 0 = true ∧
    vertexGeometry rows07 blocks07 1 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 1 = true ∧
    vertexGeometry rows07 blocks07 2 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 2 = true ∧
    vertexGeometry rows07 blocks07 3 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 3 = true ∧
    vertexGeometry rows07 blocks07 4 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 4 = true ∧
    vertexGeometry rows07 blocks07 5 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 5 = true ∧
    vertexGeometry rows07 blocks07 6 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 6 = true ∧
    vertexGeometry rows07 blocks07 7 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 7 = true ∧
    vertexGeometry rows07 blocks07 8 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 8 = true ∧
    vertexGeometry rows07 blocks07 9 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 9 = true ∧
    vertexGeometry rows07 blocks07 10 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 10 = true ∧
    vertexGeometry rows07 blocks07 11 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 11 = true ∧
    vertexGeometry rows07 blocks07 12 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 12 = true ∧
    vertexGeometry rows07 blocks07 13 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 13 = true ∧
    vertexGeometry rows07 blocks07 14 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 14 = true ∧
    vertexGeometry rows07 blocks07 15 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 15 = true ∧
    vertexGeometry rows07 blocks07 16 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 16 = true ∧
    vertexGeometry rows07 blocks07 17 = true ∧
    ordinaryGeometry ordinary03 rows07 counts07 17 = true
theorem valid07 : verified07 :=
  ⟨cert07_dim, cert07_vertex00, cert07_ordinary00, cert07_vertex01, cert07_ordinary01, cert07_vertex02, cert07_ordinary02, cert07_vertex03, cert07_ordinary03, cert07_vertex04, cert07_ordinary04, cert07_vertex05, cert07_ordinary05, cert07_vertex06, cert07_ordinary06, cert07_vertex07, cert07_ordinary07, cert07_vertex08, cert07_ordinary08, cert07_vertex09, cert07_ordinary09, cert07_vertex10, cert07_ordinary10, cert07_vertex11, cert07_ordinary11, cert07_vertex12, cert07_ordinary12, cert07_vertex13, cert07_ordinary13, cert07_vertex14, cert07_ordinary14, cert07_vertex15, cert07_ordinary15, cert07_vertex16, cert07_ordinary16, cert07_vertex17, cert07_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid07
