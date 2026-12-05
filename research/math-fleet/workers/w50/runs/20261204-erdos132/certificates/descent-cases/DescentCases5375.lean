module
public import DescentR5375Data
public import ProjectionReducedFinish
import DescentJoin5375
import Reroot5375Page0
public section
namespace Erdos132.Coverage.DescentCases.R5375
open Erdos132.Coverage Erdos132.Coverage.ProjectionReducedFinish Erdos132.Coverage.ProjectionDescent
open Erdos132.Coverage.ProjectionRerootCatalog Erdos132.Coverage.Catalogue Erdos132.Coverage.TriangleJoin
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
set_option maxRecDepth 16384
set_option maxHeartbeats 0
private def entries : List Entry := [RerootCertificates.R5375P0.e171,RerootCertificates.R5375P0.e1514]
private theorem checked : entries.all (reduces (5375 : Id))=true := Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨rfl,RerootCertificates.R5375P0.ok171⟩), Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨rfl,RerootCertificates.R5375P0.ok1514⟩), rfl⟩⟩
private theorem covers : DescentRoot.R5375.original.all (retainedOrDecreases DescentRoot.R5375.profiles entries)=true := by decide
theorem of_rows
    (singles : ∀ y : Profile, y ∈ DescentRoot.R5375.original ∨ Forbidden (graph (extensions false 1059194896 0 y.val 0)))
    (pairs : ∀ x y : Profile, ∀ c : Fin 4, x ∈ DescentRoot.R5375.profiles → y ∈ DescentRoot.R5375.profiles →
      ⟨y,c⟩ ∈ DescentRoot.R5375.adjacency x ∨ Forbidden (graph (extensions true 1059194896 x.val y.val c)))
    (t : Triple) : Step (5375 : Id) t := by
  refine ProjectionReducedFinish.step (5375 : Id) DescentRoot.R5375.original DescentRoot.R5375.profiles entries
    DescentRoot.R5375.adjacency DescentJoin.R5375.words checked covers ?_ ?_ ?_ t
  · rw [DescentJoin.R5375.parent_code]
    exact singles
  · rw [DescentJoin.R5375.parent_code]
    exact pairs
  · rw [DescentJoin.R5375.parent_code]
    exact DescentJoin.R5375.checked
end Erdos132.Coverage.DescentCases.R5375
#print axioms Erdos132.Coverage.DescentCases.R5375.of_rows
