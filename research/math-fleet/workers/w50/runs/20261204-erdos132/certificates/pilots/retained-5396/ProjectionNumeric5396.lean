module
public import ProjectionR5396Data
import ProjectionR5396
public section
namespace Erdos132.Coverage.ProjectionNumeric.R5396
open Erdos132.Coverage.ProjectionLight.R5396
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell Erdos132.Coverage.TriangleJoin
variable [hc : Cert]
include hc
theorem singles (y : Profile) : y∈Erdos132.Coverage.ProjectionRoot.R5396.profiles ∨ Forbidden (graph (extensions false 947946640 0 y.val 0)) :=
  Erdos132.Coverage.ProjectionRoot.R5396.singles y
theorem pairs (x y : Profile) (c : Fin 4) (hx : x∈Erdos132.Coverage.ProjectionRoot.R5396.profiles) (hy : y∈Erdos132.Coverage.ProjectionRoot.R5396.profiles) :
    ⟨y,c⟩∈Erdos132.Coverage.ProjectionRoot.R5396.adjacency x ∨ Forbidden (graph (extensions true 947946640 x.val y.val c)) :=
  Erdos132.Coverage.ProjectionRoot.R5396.pairs x y c hx hy
end Erdos132.Coverage.ProjectionNumeric.R5396
#print axioms Erdos132.Coverage.ProjectionNumeric.R5396.singles
#print axioms Erdos132.Coverage.ProjectionNumeric.R5396.pairs
