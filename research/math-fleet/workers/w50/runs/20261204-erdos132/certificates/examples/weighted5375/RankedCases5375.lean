module
public import RankedR5375Data
public import ProjectionRankFinish
public import RankedSixOrder
import RankedJoin5375
import RankedReroot5375Page0
public section
namespace Erdos132.Coverage.RankedCases.R5375
open Erdos132.Coverage Erdos132.Coverage.ProjectionRankFinish Erdos132.Coverage.ProjectionDescent
open Erdos132.Coverage.ProjectionRerootCatalog Erdos132.Coverage.Catalogue Erdos132.Coverage.TriangleJoin
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
set_option maxRecDepth 16384
set_option maxHeartbeats 0
private def entries : List Entry := [RankedRerootCertificates.R5375P0.e1514]
private theorem checked : entries.all (reduces Erdos132.Coverage.RankedSix.rank (5375 : Id))=true := Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨rfl,RankedRerootCertificates.R5375P0.ok1514⟩), rfl⟩
private theorem covers : RankedRoot.R5375.original.all (Erdos132.Coverage.ProjectionReducedFinish.retainedOrDecreases RankedRoot.R5375.profiles entries)=true := by decide
theorem of_rows
    (singles : ∀ y : Profile, y ∈ RankedRoot.R5375.original ∨ Forbidden (graph (extensions false 1059194896 0 y.val 0)))
    (pairs : ∀ x y : Profile, ∀ c : Fin 4, x ∈ RankedRoot.R5375.profiles → y ∈ RankedRoot.R5375.profiles →
      ⟨y,c⟩ ∈ RankedRoot.R5375.adjacency x ∨ Forbidden (graph (extensions true 1059194896 x.val y.val c)))
    (t : Triple) : Step Erdos132.Coverage.RankedSix.rank (5375 : Id) t := by
  refine ProjectionRankFinish.step Erdos132.Coverage.RankedSix.rank (5375 : Id) RankedRoot.R5375.original RankedRoot.R5375.profiles entries
    RankedRoot.R5375.adjacency RankedJoin.R5375.words checked covers ?_ ?_ ?_ t
  · rw [RankedJoin.R5375.parent_code]
    exact singles
  · rw [RankedJoin.R5375.parent_code]
    exact pairs
  · rw [RankedJoin.R5375.parent_code]
    exact RankedJoin.R5375.checked
end Erdos132.Coverage.RankedCases.R5375
#print axioms Erdos132.Coverage.RankedCases.R5375.of_rows
