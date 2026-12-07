prelude
import FleetHelpers.EighteenOrientations.Model05
import FleetHelpers.EighteenOrientations.Slices

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def rows11 : Word := #[1340, 181761, 71874, 71874, 6594, 6594, 188929, 188929, 50700, 210945, 80064, 253953, 253953, 318, 1596, 1596, 498, 1340]
def blocks11 : Word := #[253953, 6594, 1596]
def counts11 : Word := #[81, 70, 61, 56, 50, 45, 32, 27, 28, 16, 15, 5, 0, 0, 0, 0, 0, 0]
theorem cert11_dim : dimensions ordinary05 rows11 blocks11 counts11 = true := by decide +kernel
theorem cert11_vertex00 : vertexGeometry rows11 blocks11 0 = true := by decide +kernel
theorem cert11_ordinary00 : ordinaryGeometry ordinary05 rows11 counts11 0 = true := by decide +kernel
theorem cert11_vertex01 : vertexGeometry rows11 blocks11 1 = true := by decide +kernel
theorem cert11_ordinary01 : ordinaryGeometry ordinary05 rows11 counts11 1 = true := by decide +kernel
theorem cert11_vertex02 : vertexGeometry rows11 blocks11 2 = true := by decide +kernel
theorem cert11_ordinary02 : ordinaryGeometry ordinary05 rows11 counts11 2 = true := by decide +kernel
theorem cert11_vertex03 : vertexGeometry rows11 blocks11 3 = true := by decide +kernel
theorem cert11_ordinary03 : ordinaryGeometry ordinary05 rows11 counts11 3 = true := by decide +kernel
theorem cert11_vertex04 : vertexGeometry rows11 blocks11 4 = true := by decide +kernel
theorem cert11_ordinary04 : ordinaryGeometry ordinary05 rows11 counts11 4 = true := by decide +kernel
theorem cert11_vertex05 : vertexGeometry rows11 blocks11 5 = true := by decide +kernel
theorem cert11_ordinary05 : ordinaryGeometry ordinary05 rows11 counts11 5 = true := by decide +kernel
theorem cert11_vertex06 : vertexGeometry rows11 blocks11 6 = true := by decide +kernel
theorem cert11_ordinary06 : ordinaryGeometry ordinary05 rows11 counts11 6 = true := by decide +kernel
theorem cert11_vertex07 : vertexGeometry rows11 blocks11 7 = true := by decide +kernel
theorem cert11_ordinary07 : ordinaryGeometry ordinary05 rows11 counts11 7 = true := by decide +kernel
theorem cert11_vertex08 : vertexGeometry rows11 blocks11 8 = true := by decide +kernel
theorem cert11_ordinary08 : ordinaryGeometry ordinary05 rows11 counts11 8 = true := by decide +kernel
theorem cert11_vertex09 : vertexGeometry rows11 blocks11 9 = true := by decide +kernel
theorem cert11_ordinary09 : ordinaryGeometry ordinary05 rows11 counts11 9 = true := by decide +kernel
theorem cert11_vertex10 : vertexGeometry rows11 blocks11 10 = true := by decide +kernel
theorem cert11_ordinary10 : ordinaryGeometry ordinary05 rows11 counts11 10 = true := by decide +kernel
theorem cert11_vertex11 : vertexGeometry rows11 blocks11 11 = true := by decide +kernel
theorem cert11_ordinary11 : ordinaryGeometry ordinary05 rows11 counts11 11 = true := by decide +kernel
theorem cert11_vertex12 : vertexGeometry rows11 blocks11 12 = true := by decide +kernel
theorem cert11_ordinary12 : ordinaryGeometry ordinary05 rows11 counts11 12 = true := by decide +kernel
theorem cert11_vertex13 : vertexGeometry rows11 blocks11 13 = true := by decide +kernel
theorem cert11_ordinary13 : ordinaryGeometry ordinary05 rows11 counts11 13 = true := by decide +kernel
theorem cert11_vertex14 : vertexGeometry rows11 blocks11 14 = true := by decide +kernel
theorem cert11_ordinary14 : ordinaryGeometry ordinary05 rows11 counts11 14 = true := by decide +kernel
theorem cert11_vertex15 : vertexGeometry rows11 blocks11 15 = true := by decide +kernel
theorem cert11_ordinary15 : ordinaryGeometry ordinary05 rows11 counts11 15 = true := by decide +kernel
theorem cert11_vertex16 : vertexGeometry rows11 blocks11 16 = true := by decide +kernel
theorem cert11_ordinary16 : ordinaryGeometry ordinary05 rows11 counts11 16 = true := by decide +kernel
theorem cert11_vertex17 : vertexGeometry rows11 blocks11 17 = true := by decide +kernel
theorem cert11_ordinary17 : ordinaryGeometry ordinary05 rows11 counts11 17 = true := by decide +kernel

def verified11 : Prop :=
    dimensions ordinary05 rows11 blocks11 counts11 = true ∧
    vertexGeometry rows11 blocks11 0 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 0 = true ∧
    vertexGeometry rows11 blocks11 1 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 1 = true ∧
    vertexGeometry rows11 blocks11 2 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 2 = true ∧
    vertexGeometry rows11 blocks11 3 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 3 = true ∧
    vertexGeometry rows11 blocks11 4 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 4 = true ∧
    vertexGeometry rows11 blocks11 5 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 5 = true ∧
    vertexGeometry rows11 blocks11 6 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 6 = true ∧
    vertexGeometry rows11 blocks11 7 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 7 = true ∧
    vertexGeometry rows11 blocks11 8 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 8 = true ∧
    vertexGeometry rows11 blocks11 9 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 9 = true ∧
    vertexGeometry rows11 blocks11 10 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 10 = true ∧
    vertexGeometry rows11 blocks11 11 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 11 = true ∧
    vertexGeometry rows11 blocks11 12 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 12 = true ∧
    vertexGeometry rows11 blocks11 13 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 13 = true ∧
    vertexGeometry rows11 blocks11 14 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 14 = true ∧
    vertexGeometry rows11 blocks11 15 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 15 = true ∧
    vertexGeometry rows11 blocks11 16 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 16 = true ∧
    vertexGeometry rows11 blocks11 17 = true ∧
    ordinaryGeometry ordinary05 rows11 counts11 17 = true
theorem valid11 : verified11 :=
  ⟨cert11_dim, cert11_vertex00, cert11_ordinary00, cert11_vertex01, cert11_ordinary01, cert11_vertex02, cert11_ordinary02, cert11_vertex03, cert11_ordinary03, cert11_vertex04, cert11_ordinary04, cert11_vertex05, cert11_ordinary05, cert11_vertex06, cert11_ordinary06, cert11_vertex07, cert11_ordinary07, cert11_vertex08, cert11_ordinary08, cert11_vertex09, cert11_ordinary09, cert11_vertex10, cert11_ordinary10, cert11_vertex11, cert11_ordinary11, cert11_vertex12, cert11_ordinary12, cert11_vertex13, cert11_ordinary13, cert11_vertex14, cert11_ordinary14, cert11_vertex15, cert11_ordinary15, cert11_vertex16, cert11_ordinary16, cert11_vertex17, cert11_ordinary17⟩

end
end FleetHelpers.EighteenOrientations

#print axioms FleetHelpers.EighteenOrientations.valid11
