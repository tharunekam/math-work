import GhostDeletedColumnLaw
import GhostBoardFubini
import GhostPhysicalTriangle

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators

namespace WastlundGhostDeletedProjection
open WastlundExponentialBoard WastlundGhostBoardFubini WastlundGhostPhysicalTriangle
open WastlundGhostBoardMatchingLimit WastlundGhostBoardStages WastlundGhostBoardLimit
open WastlundGhostRecurrenceLimit WastlundGhostSwitch

/-- Compare positive-rate laws first, then take their common coefficient.
The truncation cube on the larger board depends on the deleted ordinary
column, so comparing the two truncation cubes pointwise would be wrong. -/
theorem stage {m n k j : ℕ} (hi : j+1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (b : Fin (n-k+j+1)) (z : ℂ) (hz : ‖z‖ < (m:ℝ)*n/k) (d : ℕ) :
    (∫ a, cubeSum d (recordedCubes (small (R:=Fin m) j univ b) z d) a
      ∂boardLaw m (n-k+j+1)) = coefficient m (n-k+j) j d z := by
  have hL := recordedColumnLimit (small (R:=Fin m) j univ b) z d
    (ratio_nonnegative (j+1) m (n-k+j+1)) (ratio_le_one (hi.trans hm))
    (stageTilt hi hm hn z hz) (deletedCompetitor (hi.trans hm) (by omega) univ b)
  have hS := stageRecordedColumns (show j≤k by omega) hm hn univ z d hz
  apply tendsto_nhds_unique _ hS
  apply hL.congr'
  have hp : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0<h := self_mem_nhdsWithin
  filter_upwards [hp] with h hh
  unfold scaled
  exact congrArg (fun y : ℂ => (h^d)⁻¹ • y)
    (WastlundGhostDeletedColumnLaw.integral j b hh z d)

end WastlundGhostDeletedProjection
