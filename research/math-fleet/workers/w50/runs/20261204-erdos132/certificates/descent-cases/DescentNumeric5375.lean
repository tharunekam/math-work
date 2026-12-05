module
public import DescentR5375Data
import DescentR5375
public section
namespace Erdos132.Coverage.DescentNumeric.R5375
open Erdos132.Coverage.DescentLight.R5375
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell Erdos132.Coverage.TriangleJoin
variable [hc : Cert]
include hc
theorem singles (y : Profile) : y∈Erdos132.Coverage.DescentRoot.R5375.original ∨ Forbidden (graph (extensions false 1059194896 0 y.val 0)) :=
  Erdos132.Coverage.DescentRoot.R5375.singles y
theorem pairs (x y : Profile) (c : Fin 4) (hx : x∈Erdos132.Coverage.DescentRoot.R5375.profiles) (hy : y∈Erdos132.Coverage.DescentRoot.R5375.profiles) :
    ⟨y,c⟩∈Erdos132.Coverage.DescentRoot.R5375.adjacency x ∨ Forbidden (graph (extensions true 1059194896 x.val y.val c)) :=
  Erdos132.Coverage.DescentRoot.R5375.pairs x y c hx hy
end Erdos132.Coverage.DescentNumeric.R5375
#print axioms Erdos132.Coverage.DescentNumeric.R5375.singles
#print axioms Erdos132.Coverage.DescentNumeric.R5375.pairs
