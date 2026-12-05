module
public import ProjectionRerootCatalog
public import RankedSixOrder
public section
namespace Erdos132.Coverage.RankedRerootCertificates.R5375P0
open Erdos132.Coverage.ProjectionRerootCatalog
set_option maxRecDepth 8192
set_option maxHeartbeats 0
@[expose] def e1514 : Entry := ⟨5375,3231,1514,175641623830858911,39⟩
theorem ok1514 : Erdos132.Coverage.ProjectionRankDescent.check Erdos132.Coverage.RankedSix.rank e1514=true := by decide
@[expose] def entries : List Entry := [e1514]
theorem all_checked : entries.all (Erdos132.Coverage.ProjectionRankDescent.check Erdos132.Coverage.RankedSix.rank) = true := Bool.and_eq_true_iff.mpr ⟨ok1514,rfl⟩
end Erdos132.Coverage.RankedRerootCertificates.R5375P0
#print axioms Erdos132.Coverage.RankedRerootCertificates.R5375P0.all_checked
