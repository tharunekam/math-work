import ExactCarrier076b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report076b0 : Projective := ⟨6,5,[(-1/11),1,-4,7,-5,1],#[[1,0,0,0,0],[14,-110,286,-253,55],[-7,44,-77,55,-11],[20,-143,330,-264,55],[-28,220,-539,462,-99],[0,1,0,0,0]]⟩

theorem normalized076b0 (x : ℝ) (root : series x [(-1/11),1,-4,7,-5,1]=0) :
    atRoot ((11:ℝ)*x) exact076b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((11:ℝ)*x)
      (exact076b0.equations.getD (geo076b0.old.getD j.val 0) [])=
      (14641:ℝ)*series x (report076b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((11:ℝ)*x) [-14641,14641,-5324,847,-55,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (161051:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((11:ℝ)*x) [14641,0,0,0,0]=
        (14641:ℝ)*series x [1,0,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((11:ℝ)*x) [204974,-146410,34606,-2783,55]=
        (14641:ℝ)*series x [14,-110,286,-253,55]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((11:ℝ)*x) [-102487,58564,-9317,605,-11]=
        (14641:ℝ)*series x [-7,44,-77,55,-11]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((11:ℝ)*x) [292820,-190333,39930,-2904,55]=
        (14641:ℝ)*series x [20,-143,330,-264,55]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((11:ℝ)*x) [-409948,292820,-65219,5082,-99]=
        (14641:ℝ)*series x [-28,220,-539,462,-99]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((11:ℝ)*x) [0,1331,0,0,0]=
        (14641:ℝ)*series x [0,1,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized076b0
