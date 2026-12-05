module
public import ProjectionModelFinish
import SpecificJoin5375
import ProjectionLightDischarge5375
import ProjectionNumeric5375
public section
namespace Erdos132.Coverage.SpecificModel.R5375
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.Coverage.TriangleJoin
open Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.JoinReplay.R5375
set_option maxRecDepth 16384
set_option maxHeartbeats 0
private theorem unique_checked : verifyList (ProjectionModelFinish.check Parent 5523)
    (triangles profiles adjacency) words = true := by
  rw [full_join]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, word0⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, word1⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, word2⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, word3⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, word4⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, word5⟩,rfl⟩⟩⟩⟩⟩⟩
theorem target_has_nine_sites : sites (5523 : Id) = 9 := by decide
theorem classify (t : Triple) : Forbidden (ambient (codes (5375 : Id)) t) ∨
    Embeds (model (sites (5523 : Id)) (codes (5523 : Id)))
      (ambient (codes (5375 : Id)) t) := by
  letI : ProjectionLight.R5375.Cert := ProjectionLight.R5375.verified
  rw [parent_code]
  exact ProjectionModelFinish.classify Parent 5523 profiles adjacency words
    ProjectionNumeric.R5375.singles ProjectionNumeric.R5375.pairs unique_checked t
end Erdos132.Coverage.SpecificModel.R5375
#print axioms Erdos132.Coverage.SpecificModel.R5375.classify
