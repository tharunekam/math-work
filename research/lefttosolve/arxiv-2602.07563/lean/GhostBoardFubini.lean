import GhostBoardStages
import GhostBoardProduct

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace WastlundGhostBoardFubini

open WastlundGhostBoardSections WastlundGhostBoardLimit WastlundGhostBoardObservable
open WastlundGhostBoardMoments WastlundExponentialBoard WastlundGhostDisintegration
open WastlundGhostBoardMatchingLimit WastlundGhostBoardRegroup WastlundGhostBoardStages
open WastlundGhostStatistic WastlundGhostStatisticLimit WastlundGhostMixed WastlundGhostMixedLimit
open WastlundGhostRecurrenceLimit WastlundGhostSwitch

variable {m n : ℕ}

theorem stageRecordedColumns {i k : ℕ} (hi : i ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (S : Set (Fin (n-k+i))) (z : ℂ) (d : ℕ) (hz : ‖z‖ < (m:ℝ)*n/k) :
    let F := family (R:=Fin m) i S
    Tendsto (scaled d (columnExpectation (recordedData F z d))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m (n-k+i))) :=
  recordedColumnLimit _ z d (ratio_nonnegative _ _ _) (ratio_le_one (hi.trans hm))
    (stageTilt hi hm hn z hz) (fullCompetitor (hi.trans hm) (by omega) S)

theorem stageMixedColumns {i k : ℕ} (hi : i+1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (S T : Set (Fin (n-k+i+1))) (b : Fin (n-k+i+1)) (z : ℂ) (d : ℕ)
    (hz : ‖z‖ < (m:ℝ)*n/k) :
    let F := small (R:=Fin m) i S b
    let G := family (R:=Fin m) (i+1) T
    Tendsto (scaled d (columnExpectation (mixedData F G z d))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes F G z d) a ∂boardLaw m (n-k+i+1))) :=
  mixedColumnLimit _ _ z d (ratio_nonnegative _ _ _) (ratio_le_one (hi.trans hm))
    (stageTilt hi hm hn z hz) (deletedCompetitor (hi.trans hm) (by omega) S b)
    (fullCompetitor (hi.trans hm) (by omega) T)

end WastlundGhostBoardFubini
