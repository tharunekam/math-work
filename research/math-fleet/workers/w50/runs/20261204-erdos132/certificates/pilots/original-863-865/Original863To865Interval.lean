module
public import Original863To865Part0
public section
namespace Erdos132.Coverage.Original863To865
open Erdos132.Coverage.Catalogue
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 6000
@[expose] def bits : Nat := 430511045030976729987466066891282825455061542132502730807257462663892344326837223060536290427390522703379481676127750048434412213568435837602449214230358721497318100649052717394791616096043154524076919811484208194193918962178394684087110018749867488563383238656
theorem covered : ProjectionDirectRange.InMask bits := Original863To865Part0.covered
theorem checked : ProjectionDirectRange.window bits 863 3 = true := by decide
theorem classify (i : Id) (lower : 863 ≤ i.val) (upper : i.val ≤ 865)
    (six : sites i = 6) (live : ReducedExcluded.excluded i = false) :
    ∀ t : TriangleJoin.Triple, ProjectionFinish.Classified (ProjectionFinish.ambient (codes i) t) :=
  ProjectionDirectRange.of_window bits 863 3 covered checked i lower (by omega) six live
end Erdos132.Coverage.Original863To865
#print axioms Erdos132.Coverage.Original863To865.covered
#print axioms Erdos132.Coverage.Original863To865.checked
#print axioms Erdos132.Coverage.Original863To865.classify
