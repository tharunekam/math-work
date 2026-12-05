module
public import ProjectionRerootCatalog
public section
namespace Erdos132.Coverage.RerootCertificates.R5375P0
open Erdos132.Coverage.ProjectionRerootCatalog
set_option maxRecDepth 8192
set_option maxHeartbeats 0
@[expose] def e171 : Entry := ⟨5375,5364,171,513410582303544564,141⟩
theorem ok171 : check e171=true := by decide
@[expose] def e1514 : Entry := ⟨5375,3231,1514,175641623830858911,39⟩
theorem ok1514 : check e1514=true := by decide
@[expose] def entries : List Entry := [e171,e1514]
theorem all_checked : entries.all check = true := Bool.and_eq_true_iff.mpr ⟨ok171,Bool.and_eq_true_iff.mpr ⟨ok1514,rfl⟩⟩
end Erdos132.Coverage.RerootCertificates.R5375P0
#print axioms Erdos132.Coverage.RerootCertificates.R5375P0.all_checked
