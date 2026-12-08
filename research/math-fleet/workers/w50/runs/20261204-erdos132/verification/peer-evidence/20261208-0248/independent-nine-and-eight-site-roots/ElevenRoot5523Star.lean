import ElevenRootExtension
import StarPhysicalComplete

noncomputable section
namespace Erdos132.ElevenRootExtension
open Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage (edgePos)
open Erdos132.Coverage.Catalogue (Id codes)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The explicitly enumerated fifth-colour obstructions on the nine-site
root give a direct physical exclusion for its canonical four-colour word. -/
theorem root_5523 : RootExcluded 9 (word 9 (5523 : Id)) := by
  apply root_excluded_of_no_extension (by decide) Erdos132.StarRoot5523.Physical.base
  · intro i j lt
    have listed : Listed 9 (5523 : Id) := Or.inr (Or.inr (Or.inr ⟨rfl,by decide,by decide⟩))
    rw [decoded listed lt]
    have code : codes (5523 : Id)=2268414264231282321924 := by decide +kernel
    change (2268414264231282321924 / 4^(edgePos 9 i.val j.val))%4 =
      (codes (5523 : Id) / 4^(edgePos 9 i.val j.val))%4
    rw [code]
  · exact Erdos132.StarRoot5523.Physical.no_extension

theorem excluded_5523 : GlobalRootExcluded 9 (word 9 (5523 : Id)) :=
  global_of_excluded root_5523

end Erdos132.ElevenRootExtension
#print axioms Erdos132.ElevenRootExtension.root_5523
#print axioms Erdos132.ElevenRootExtension.excluded_5523
