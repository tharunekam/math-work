module
prelude
public import PuncturedSumFibers
public import SortedTripleMask

@[expose] public section
namespace Erdos41.PuncturedThirteen
open PuncturedSumFibers

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def row : List Nat := [0,10647,25203,29126,29335,38841,39631,39634,49347,49696,54809,69155,79662]
def lowerEdges : List (List Nat) := [[39631,54809,38841,25203],[69155,49347,10647,29335],[79662,29126,0,49696]]
def upperEdges : List (List Nat) := [[39634,0,69155,49696],[29335,10647,38841,79662],[54809,25203,49347,29126]]

theorem b3 : UniqueAt 3 (fun x => x ∈ row) :=
  SortedTripleMask.b3_of_pass row (by decide +kernel)

theorem lower : Punctured row 4 3 158484 := by
  refine ⟨39634,lowerEdges,by decide +kernel,by decide,?_⟩
  intro edge member
  simp [lowerEdges] at member
  rcases member with rfl | rfl | rfl <;> decide

theorem upper : Punctured row 4 3 158485 := by
  refine ⟨39631,upperEdges,by decide +kernel,by decide,?_⟩
  intro edge member
  simp [upperEdges] at member
  rcases member with rfl | rfl | rfl <;> decide

theorem global_palette : UniqueAt 3 (Punctured row 4 3) :=
  inherits row 3 4 3 (by decide) b3

end Erdos41.PuncturedThirteen
#print axioms Erdos41.PuncturedThirteen.b3
#print axioms Erdos41.PuncturedThirteen.lower
#print axioms Erdos41.PuncturedThirteen.upper
#print axioms Erdos41.PuncturedThirteen.global_palette
