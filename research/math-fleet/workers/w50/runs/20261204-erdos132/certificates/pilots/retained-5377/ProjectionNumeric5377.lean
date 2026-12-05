module
public import ProjectionR5377Data
import ProjectionR5377
public section
namespace Erdos132.Coverage.ProjectionNumeric.R5377
open Erdos132.Coverage.ProjectionLight.R5377
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell Erdos132.Coverage.TriangleJoin
variable [hc : Cert]
include hc
theorem singles (y : Profile) : y∈Erdos132.Coverage.ProjectionRoot.R5377.profiles ∨ Forbidden (graph (extensions false 355665936 0 y.val 0)) :=
  Erdos132.Coverage.ProjectionRoot.R5377.singles y
theorem pairs (x y : Profile) (c : Fin 4) (hx : x∈Erdos132.Coverage.ProjectionRoot.R5377.profiles) (hy : y∈Erdos132.Coverage.ProjectionRoot.R5377.profiles) :
    ⟨y,c⟩∈Erdos132.Coverage.ProjectionRoot.R5377.adjacency x ∨ Forbidden (graph (extensions true 355665936 x.val y.val c)) :=
  Erdos132.Coverage.ProjectionRoot.R5377.pairs x y c hx hy
end Erdos132.Coverage.ProjectionNumeric.R5377
#print axioms Erdos132.Coverage.ProjectionNumeric.R5377.singles
#print axioms Erdos132.Coverage.ProjectionNumeric.R5377.pairs
